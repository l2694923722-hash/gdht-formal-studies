# Case 02 · Joint recovery under simultaneous and shared service

WhiteMoonsoil Ω-Lab Research Team · Jilin Province WhiteMoonsoil Technology Co., Ltd. · Yide Lin

2 December 2026 · Lean 4.12.0

Two queues each contain one job. If both queues receive service in the same step, both empty after one step. If they share one server that completes one job per step, two steps are necessary. This entry states the corresponding bounds for arbitrary natural-number workloads and identifies the local condition needed to use each bound.

## Simultaneous recovery

Fix a controller, let the system start in an invariant domain, and allow any input sequence that is legal along the resulting trajectory. Choose two natural-valued ranks, one for each recovery goal. Under every legal step in the domain, each positive rank must fall by at least one, and a zero rank must stay zero. A zero rank must imply its corresponding goal. If the initial ranks are (d) and (k), both goals then hold at every time (t ≥ max(d,k)).

The key assumption is about the **same transition**. An action that decreases the first rank and a different action that decreases the second rank do not by themselves furnish the joint bound. The Lean theorem is `joint_recovery`. Its specialization `parallel_example` applies it to two queues with simultaneous service.

## Shared service and a sharp counterexample

Suppose instead that only the sum of the two ranks is guaranteed to decrease by at least one per step while positive and stay zero thereafter. Both ranks are zero by time (d+k), and remain zero. The theorem `serial_recovery` applies even when work is transferred between the two ranks, provided the total satisfies this condition.

For two queues with no arrivals and one work-conserving server, `queue_exact_time` proves that the total work remaining at every step is exactly `max(0, d + k − t)`, for every sequence of tie-breaking decisions. Starting at `(1, 1)` gives a counterexample to using the simultaneous bound with shared service. Thus the sum deadline is attained on this example.

## Check the proofs

From this directory, with Lean 4.12.0 and its standard library installed, run

```sh
lean -DwarningAsError=true Case02.lean
```

Successful checking exits with status zero and prints the axiom dependencies of all nine lemmas, theorems and examples. The file contains the complete state-transition definitions for both examples.

Case 01 studied the conditions for predicting a particular material system after discarding microscopic positions. Case 02 studies how progress assumptions on a coupled transition determine a recovery deadline. [Series index and Case 01](../../README.md)
