import Std

namespace GDHT.Case02

universe u w
variable {X : Type u} {U : Type w}

/-- Inputs can contain a disturbance. Fix the feedback policy inside F before
    quantifying over input streams. Time zero is the initial state. -/
def run (F : X → U → X) (u : Nat → U) (x : X) : Nat → X
  | 0 => x
  | n+1 => F (run F u x n) (u n)

theorem invariant (p : Nat → X) (I : X → Prop) (start : I (p 0))
    (step : ∀ n, I (p n) → I (p (n+1))) : ∀ n, I (p n) := by
  intro n
  induction n with
  | zero => exact start
  | succ n ih => exact step n ih

/-- Each local step consumes at least one unit of rank, including zero closure. -/
theorem rank_budget (r : Nat → Nat) (decr : ∀ n, r (n+1) ≤ r n - 1) :
    ∀ n, r n ≤ r 0 - n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := decr n
    omega

/-- Same coupled transition, same admissible input sequence, two local certificates. -/
theorem joint_recovery (F : X → U → X) (u : Nat → U) (x : X)
    (I : X → Prop) (legal : X → U → Prop) (r k : X → Nat) (P Q : X → Prop)
    (start : I x) (inputs : ∀ n, legal (run F u x n) (u n))
    (closed : ∀ s a, I s → legal s a → I (F s a))
    (progress : ∀ s a, I s → legal s a →
      r (F s a) ≤ r s - 1 ∧ k (F s a) ≤ k s - 1)
    (finish : ∀ s, I s → (r s = 0 → P s) ∧ (k s = 0 → Q s)) :
    ∀ n, max (r x) (k x) ≤ n → P (run F u x n) ∧ Q (run F u x n) := by
  have safe := invariant (run F u x) I start (fun n ih => closed _ _ ih (inputs n))
  have both := fun n => progress _ _ (safe n) (inputs n)
  have hr := rank_budget (fun n => r (run F u x n)) (fun n => (both n).1)
  have hk := rank_budget (fun n => k (run F u x n)) (fun n => (both n).2)
  intro n hn
  have ar := hr n
  have ak := hk n
  change r (run F u x n) ≤ r x - n at ar
  change k (run F u x n) ≤ k x - n at ak
  exact ⟨(finish _ (safe n)).1 (by omega), (finish _ (safe n)).2 (by omega)⟩

/-- When only the total workload descends, serial service gives a sum deadline. -/
theorem serial_recovery (p : Nat → X) (r k : X → Nat)
    (dec : ∀ n, r (p (n+1)) + k (p (n+1)) ≤ (r (p n) + k (p n)) - 1) :
    ∀ n, r (p 0) + k (p 0) ≤ n → r (p n) = 0 ∧ k (p n) = 0 := by
  intro n hn
  have h := rank_budget (fun i => r (p i) + k (p i)) dec n
  omega

def parallelStep (s : Nat × Nat) (_ : Unit) : Nat × Nat := (s.1 - 1, s.2 - 1)

theorem parallel_example (s : Nat × Nat) :
    ∀ n, max s.1 s.2 ≤ n →
      (run parallelStep (fun _ => ()) s n).1 = 0 ∧
      (run parallelStep (fun _ => ()) s n).2 = 0 :=
  joint_recovery parallelStep (fun _ => ()) s (fun _ => True) (fun _ _ => True)
    Prod.fst Prod.snd (fun x => x.1 = 0) (fun x => x.2 = 0) trivial
    (fun _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => ⟨Nat.le_refl _, Nat.le_refl _⟩) (fun _ _ => ⟨id, id⟩)

/-- Single-server example. a single server services one of two nonempty queues.
    Arbitration can change arbitrarily, but the server is work-conserving. -/
def serve : Nat × Nat → Bool → Nat × Nat
  | (0, y), _ => (0, y-1)
  | (x+1, 0), _ => (x, 0)
  | (x+1, y+1), true => (x, y+1)
  | (x+1, y+1), false => (x+1, y)

theorem work_step (s : Nat × Nat) (a : Bool) :
    (serve s a).1 + (serve s a).2 = (s.1 + s.2) - 1 := by
  obtain ⟨x,y⟩ := s
  cases x <;> cases y <;> cases a <;> simp [serve] <;> omega

theorem queue_exact_time (s : Nat × Nat) (u : Nat → Bool) :
    ∀ n, (run serve u s n).1 + (run serve u s n).2 = (s.1 + s.2) - n := by
  intro n
  induction n with
  | zero => simp [run]
  | succ n ih => simp only [run, work_step, ih]; omega

theorem serial_example (s : Nat × Nat) (u : Nat → Bool) :
    ∀ n, s.1 + s.2 ≤ n → (run serve u s n).1 = 0 ∧ (run serve u s n).2 = 0 :=
  serial_recovery (run serve u s) Prod.fst Prod.snd
    (fun n => Nat.le_of_eq (work_step _ (u n)))

theorem max_fails_on_shared_server :
    (serve (1,1) true).1 + (serve (1,1) true).2 ≠ 0 ∧ max 1 1 = 1 := by decide

#print axioms invariant
#print axioms rank_budget
#print axioms joint_recovery
#print axioms serial_recovery
#print axioms parallel_example
#print axioms work_step
#print axioms queue_exact_time
#print axioms serial_example
#print axioms max_fails_on_shared_server

end GDHT.Case02
