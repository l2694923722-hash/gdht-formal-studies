# GDHT Case 03 · More distinguishable states with fewer tests

[Interactive experiment](index.html) · [中文说明](中文说明.md) · [Lean proof](Case03.lean) · [Exhaustive check](check.py)

**Question.** How much of an apparent jump in capability could a change in the observation protocol produce on its own?

Twelve switches control a lamp. The lamp lights exactly when all switches are on. An intervention sets selected switches to ON and leaves the others untouched. Any initial configuration is possible. The observer sees only the lamp.

Allow one step that sets at most one switch. There are **14 distinguishable classes**. All switches on gives one class. Each of the twelve ways to have just one switch off gives its own class. Every remaining configuration keeps the lamp dark under every allowed test.

Now allow repeated steps with the same one-switch limit. To read the original value of switch seven, turn on the other eleven and check the lamp. Any two distinct configurations differ at some position, so some common sequence separates them. An exact representation that predicts the lamp and updates consistently under every step must distinguish **all 4,096 configurations**.

The device has stayed fixed. The change in observable distinctions comes entirely from the horizon. This example supplies a control for studies of emergence that compare systems under different interventions or evaluation horizons.

## Two exact counts

Let $A$ be the set of initially OFF switches among $d\ge1$ switches. A test $Q$ sets its members to ON and returns a single final reading

$$
L(A,Q)=\mathbf{1}\{A\subseteq Q\}.
$$

Each test uses a fresh copy of the same initial configuration. The budget permits every $Q$ with $|Q|\le r$, where $0\le r\le d$. Two initial configurations belong to the same class if every allowed test gives the same reading. We ask for the smallest **fixed panel** that preserves the entire partition. Observations are noiseless and the tests are chosen in advance.

| Budget $r$ for 12 switches | Distinguishable classes | Minimum fixed panel |
|---:|---:|---:|
| 0 | 2 | 1 |
| 1 | 14 | 12 |
| 4 | 795 | 495 |
| 6 | 2,511 | 924 |
| 9 | 4,018 | 220 |
| 11 | 4,096 | 12 |
| 12 | 4,096 | 12 |

**Proposition 1.** The number of classes is

$$
C(d,r)=\sum_{j=0}^r\binom{d}{j}+\mathbf 1\{r<d\}.
$$

Every deficit larger than the budget gives an all-dark response. Every other deficit forms a singleton class. For two distinct legal deficits, use one that does not contain the other as a test. For a legal and an illegal deficit, test the legal one.

**Proposition 2.** The smallest fixed panel has size

$$
T(d,r)=\binom{d}{\min(r,d-1)}.
$$

Suppose $r<d$. For each size-$r$ set $Q$, compare the configuration missing exactly $Q$ with the all-OFF configuration. Only $Q$ itself separates them, making every test of size $r$ necessary. These tests also suffice. An all-dark response identifies the class above the budget. Otherwise the intersection of the successful tests equals the missing set. Each nonmissing position can be omitted from some size-$r$ completion.

When $r=d$, the full-set test always succeeds. Removing that constant column reduces the problem to $r=d-1$. Increasing the budget from six to eleven therefore reduces the smallest complete panel from 924 to 12 and reveals more classes at the same time.

## An arbitrary finite menu of tests

For each position $i$, keep every inclusion-maximal allowed test that omits $i$. Take the union over positions and remove duplicates. The resulting panel is the unique least subfamily preserving all distinctions.

**Necessity.** If $Q$ is maximal among tests omitting $i$, compare the deficits $Q$ and $Q\cup\{i\}$. Any distinguishing test must contain $Q$ and omit $i$. Maximality forces that test to be $Q$ itself.

**Sufficiency.** Suppose some test lights the lamp for deficit $A$ and leaves it dark for deficit $B$. Choose a member of $B$ missed by that test. Extend the test to a maximal one still avoiding that member. Finiteness ensures termination. The extended test still distinguishes the two deficits.

## Repeated interventions

With one switch allowed per step, a common continuation of at most $h$ steps can activate precisely the sets of size at most $\min(h,d)$. The observation partition is therefore given by Proposition 1 with this budget. Every distinct pair can be separated within $d-1$ steps. This uniform bound is sharp for $d\ge2$. Starting from all switches off or just one on, fewer than $d-1$ steps leave both lamps dark.

Within GDHT the example isolates closure under updates (H) and the choice of interventions (T). A partition sufficient for a one-step measurement may fail to support consistent repeated updates. For a comparison across learning stages, hold the allowed inputs, intervention budget, observation horizon and scoring rule fixed. The example makes no claim of spontaneous emergence in a trained system.

## Verification

Open the local HTML file for a bilingual interactive example. Run the following commands in this directory. Lean 4.12.0 uses its standard library. Python 3.10 or newer needs no extra packages.

~~~sh
lean -DwarningAsError=true Case03.lean
python -I -B check.py
~~~

Lean reports axiom dependencies for 13 declarations. The key statements are the necessity and sufficiency of the maximal tests, the partition for downward-closed menus, and injectivity of any exact, update-consistent representation for repeated singleton interventions. The binomial counts and sharp horizon argument appear in the text. The program independently computes response signatures for all 90 budgets on one through twelve switches. It also checks all 256 test families on three switches and every subfamily. It prints the full twelve-switch table and exits with zero on success.

## Context

Distinguishing states by a common continuation is a classical [automata-theoretic argument](https://theory.stanford.edu/~trevisan/cs103-14/lecture15.pdf). The minimum-panel construction is related to [attribute reduction in formal concept analysis](https://iccl.inf.tu-dresden.de/w/images/4/49/IntroFCA-RW2019.pdf). This case places both questions in a single reproducible example with explicit observation budgets.
