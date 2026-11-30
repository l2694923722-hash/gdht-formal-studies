"""SMT obligations for the two-component material subsystem and concrete implementation parity."""
from itertools import product
from pathlib import Path
import json
import z3 as z

ROOT = Path(__file__).resolve().parent
from material import Plant, micro_plant, macro_plant


def bit(flag):
    return z.If(flag,1,0)


def count(mask):
    return bit(mask & 1 != 0) + bit(mask & 2 != 0)


def pool(s):
    a,b,f,l,p = s
    return count(a),count(b),f,l,p


def micro(s,r,on):
    a,b,f,l,p = s
    ar,br = z.And(p==0,a==3),z.And(p==1,b==3)
    a,b,f = z.If(ar,a & 2,a),z.If(br,b & 1,b),f+bit(ar)+bit(br)
    enabled = z.And(on,r>=2)
    birth_a = z.And(enabled,f>0,a!=3,b!=0)
    birth_b = z.And(enabled,f>bit(birth_a),b!=3,a!=0)
    def fill(mask,first,allowed):
        target = z.If(mask & first == 0,first,3 ^ first)
        return z.If(allowed,mask | target,mask)
    one,two = z.BitVecVal(1,2),z.BitVecVal(2,2)
    return (fill(a,z.If(p==0,one,two),birth_a),fill(b,z.If(p==0,two,one),birth_b),
            f-bit(birth_a)-bit(birth_b),l,1-p)


def macro(s,r,on):
    a,b,f,l,p=s
    ra,rb=bit(z.And(p==0,a==2)),bit(z.And(p==1,b==2))
    a,b,f=a-ra,b-rb,f+ra+rb
    ba=bit(z.And(on,r>=2,a<2,b>0,f>0))
    bb=bit(z.And(on,r>=2,b<2,a>0,f>ba))
    return a+ba,b+bb,f-ba-bb,l,1-p


def equal(xs,ys):
    return z.And(*[x==y for x,y in zip(xs,ys)])


def main():
    a,b=z.BitVecs("a b",2)
    f,l,p,r=z.Ints("feed lost phase reserve")
    on=z.Bool("production")
    before=(a,b,f,l,p)
    q=pool(before)
    after=micro(before,r,on)
    out=pool(after)
    domain=z.And(f>=0,l>=0,z.Or(p==0,p==1))
    obligations={}
    def prove(name,premises,claim):
        solver=z.Solver()
        solver.add(domain,premises,z.Not(claim))
        result=solver.check()
        if result!=z.unsat:
            raise ValueError((name,result,solver.model() if result==z.sat else None))
        obligations[name]=str(result)
    prove("material_and_domain",True,z.And(sum(q[:4])==sum(out[:4]),out[2]>=0,out[3]==l,
                                           z.Or(out[4]==0,out[4]==1)))
    prove("exact_quotient",True,equal(out,macro(q,r,on)))
    prove("both_empty_absorbing",z.And(a==0,b==0),z.And(out[0]==0,out[1]==0))
    repaired=q
    for _ in range(3):
        repaired=tuple(z.simplify(x) for x in macro(repaired,2,True))
    prove("repair_by_three",z.And(q[0]+q[1]>0,sum(q[:3])>=4),
          z.And(repaired[0]==2,repaired[1]==2))
    prove("full_persists",z.And(a==3,b==3,r>=2,on),z.And(out[0]==2,out[1]==2))
    prove("no_missing_component_penalty",z.And(q[0]+q[1]>0,sum(q[:3])>=4,r>=2,on),
          z.And(out[0]>0,out[1]>0,sum(out[:3])>=4))
    # The reference Python transition is checked for every concrete state of the eight-unit experiment.
    checked=0
    for av,bv,fv,pv in product(range(4),range(4),range(9),range(2)):
        lv=8-av.bit_count()-bv.bit_count()-fv
        if lv<0:
            continue
        plant=Plant(av,bv,fv,lv,pv)
        for rv,flag in product(range(1,9),(False,True)):
            literal=(z.BitVecVal(av,2),z.BitVecVal(bv,2),z.IntVal(fv),z.IntVal(lv),z.IntVal(pv))
            # Use substitutions into the already-built symbolic transition.
            pairs=list(zip((*before,r,on),(*literal,z.IntVal(rv),z.BoolVal(flag))))
            def values(exprs):
                return tuple(z.simplify(z.substitute(e,*pairs)).as_long() for e in exprs)
            py=micro_plant(plant,rv,flag)
            assert values(after)==(py.a,py.b,py.feed,py.lost,py.phase)
            assert values(macro(q,r,on))==macro_plant(plant.pooled(),rv,flag)
            checked+=1
    counter=[macro_plant((2,2,4,0,phase),2,False) for phase in (0,1)]
    assert counter[0][:4]!=counter[1][:4]
    report=dict(z3=z.get_version_string(),negated_obligations=obligations,
                concrete_inputs=checked,without_phase_counterexample=counter)
    (ROOT/"results.json").write_text(json.dumps(report,indent=2),encoding="utf-8")
    print(report)


if __name__=="__main__":
    main()
