# GDHT Formal Studies

**Tide (潮汐)** is the name of the G*DHT mathematical framework. This series documents its formal case studies. Each case states its assumptions, result and verification method.

WhiteMoonsoil Ω-Lab Research Team · Jilin Province WhiteMoonsoil Technology Co., Ltd. · Yide Lin

| Entry | Research question | Verification |
|---|---|---|
| [Case 01 · Macroscopic closure and conditional recovery](#case-01--macroscopic-closure-and-conditional-recovery) | Which microscopic details can be discarded while preserving the next macroscopic state? | Z3 and exhaustive implementation checks |
| [Case 02 · Joint recovery under simultaneous and shared service](cases/02-joint-recovery/README.md) | When do two recovery deadlines combine by maximum, and when is their sum required? | Lean 4 |
| [Case 03 · More distinguishable states with fewer tests](cases/03-intervention-budgets/README.md) | How do the intervention budget and observation horizon change which states can be distinguished? | Lean 4, exhaustive Python checks and an offline interactive example |

[Series archive](https://doi.org/10.5281/zenodo.24710951) · [Version 0.1.0](https://doi.org/10.5281/zenodo.24710952) · [Version 0.2.0](https://doi.org/10.5281/zenodo.24737129) · [Case 03 in Chinese](cases/03-intervention-budgets/中文说明.md)

## Case 01 · Macroscopic closure and conditional recovery

WhiteMoonsoil Ω-Lab Research Team · Jilin Province WhiteMoonsoil Technology Co., Ltd. · Yide Lin

In a finite two-component system, the component counts, inventory, losses, and turnover phase determine the next macroscopic state under a given control input. The specific positions of the components can be omitted. The turnover phase is necessary for this projection to determine the next state across the full domain.

The reference model tracks two positions for each component type, nonnegative integer inventory and losses, and a binary turnover phase. The phase alternates at each step. Production requires the other component type to be present, production to be enabled, external reserve to be at least two, and material to be available. The one-step update is specified in `material.py`.

For the microscopic transition `F`, macroscopic transition `M`, projection `h`, and control `u`, the checker verifies `h(F(x, u)) = M(h(x), u)` for every legal state. By induction, the equality holds for any finite sequence of shared controls. If the phase is omitted, begin with two of each component, four units of inventory, zero losses, and production disabled. Depending on the hidden phase, the next count pair can be `(1, 2)` or `(2, 1)`.

The checker tests six claims covering material accounting and domain preservation, one-step closure, absorption when both types are absent, three-step recovery, maintenance of full occupancy, and persistence of the recovery conditions. Three-step recovery requires at least one component to remain initially, at least four total units across components and internal inventory, production enabled for all three steps, sufficient external reserve at every step, and no further external removals. The results concern this specified finite system.

## Reproduce the checks

Use Python 3.10 or newer with assertions enabled.

```sh
python -m pip install -r requirements.txt
python check.py
```

Z3 should return `unsat` for the negation of each of the six claims. A separate comparison checks the two implementations on 3,584 concrete inputs with total material 8 and external reserve ranging from 1 to 8. Compare the resulting `results.json` with `expected.json`. The symbolic checks use the solver and the supplied specification.

## Contact

WhiteMoonsoil Ω-Lab · [Website](https://whitemoonsoil.com/) · [Research and partnerships](mailto:whitemoonsoil@163.com)
