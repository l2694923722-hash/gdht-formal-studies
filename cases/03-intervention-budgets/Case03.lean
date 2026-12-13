import Std

/- The independent switches example. A subset is represented by a predicate.
   A state lists the missing switches. A test lists the switches to turn on. -/
namespace Case03
open Classical

variable {I : Type}

def Fits (a b : I → Prop) : Prop := ∀ i, a i → b i
def Covers (qs : List (I → Prop)) (a : I → Prop) : Prop :=
  ∃ q, q ∈ qs ∧ Fits a q

def Same (tests : (I → Prop) → Prop) (a b : I → Prop) : Prop :=
  ∀ q, tests q → (Fits a q ↔ Fits b q)

def Necessary (qs : List (I → Prop)) (q : I → Prop) : Prop :=
  q ∈ qs ∧ ∃ i, ¬ q i ∧ ∀ p ∈ qs, Fits q p → ¬ p i → p = q

def LeftAfter (a q : I → Prop) : I → Prop := fun i => a i ∧ ¬ q i

theorem response (a q : I → Prop) :
    (∀ i, ¬ LeftAfter a q i) ↔ Fits a q := by
  constructor
  · intro no i hi
    exact Classical.byContradiction (fun hn => no i ⟨hi,hn⟩)
  · intro h i b
    exact b.2 (h i b.1)

theorem accumulate (a q p : I → Prop) :
    LeftAfter (LeftAfter a q) p = LeftAfter a (fun i => q i ∨ p i) := by
  funext i
  apply propext
  simp only [LeftAfter, not_or, and_assoc]

theorem trans {a b c : I → Prop} (ab : Fits a b) (bc : Fits b c) : Fits a c :=
  fun i hi => bc i (ab i hi)

-- A finite list contains a maximal allowed superset avoiding a specified coordinate.
theorem extend (qs : List (I → Prop)) (a : I → Prop) (i : I)
    (some : ∃ p ∈ qs, Fits a p ∧ ¬ p i) :
    ∃ q ∈ qs, Fits a q ∧ ¬ q i ∧ (∀ p ∈ qs, Fits q p → ¬ p i → p = q) := by
  induction qs with
  | nil => simp at some
  | cons h tail ih =>
    by_cases larger : ∃ p ∈ tail, Fits a p ∧ ¬ p i
    · obtain ⟨q, hq, aq, qi, mx⟩ := ih larger
      by_cases up : Fits q h ∧ ¬ h i
      · refine ⟨h,by simp,trans aq up.1,up.2,?_⟩
        intro b hb hb' bi
        rcases List.mem_cons.mp hb with eq | mt
        · exact eq
        · have e := mx b mt (trans up.1 hb') bi
          subst b
          funext j
          exact propext ⟨up.1 j,hb' j⟩
      · refine ⟨q,List.mem_cons_of_mem h hq,aq,qi,?_⟩
        intro b hb qb bi
        rcases List.mem_cons.mp hb with eq | mt
        · subst b
          exact (up ⟨qb,bi⟩).elim
        · exact mx b mt qb bi
    · obtain ⟨p, hp, ap, pi⟩ := some
      rcases List.mem_cons.mp hp with e | e
      · subst p
        refine ⟨h, by simp, ap, pi, ?_⟩
        intro b hb hb' bi
        rcases List.mem_cons.mp hb with eq | mt
        · exact eq
        · exact (larger ⟨b,mt,trans ap hb',bi⟩).elim
      · exact (larger ⟨p,e,ap,pi⟩).elim

theorem distinguish (qs : List (I → Prop)) (a b q : I → Prop)
    (mem : q ∈ qs) (yes : Fits a q) (no : ¬ Fits b q) :
    ∃ p, Necessary qs p ∧ Fits a p ∧ ¬ Fits b p := by
  have ex : ∃ i, b i ∧ ¬ q i := by
    apply Classical.byContradiction
    intro bad
    exact no (fun i hi => Classical.byContradiction (fun hn => bad ⟨i,hi,hn⟩))
  obtain ⟨i,bi,qi⟩ := ex
  obtain ⟨p,mem',ap,pi,mx⟩ := extend qs a i ⟨q,mem,yes,qi⟩
  exact ⟨p, ⟨mem',i,pi,mx⟩,ap, fun bp => pi (bp i bi)⟩

theorem sufficient (qs : List (I → Prop)) (a b : I → Prop)
    (h : Same (Necessary qs) a b) : Same (fun p => p ∈ qs) a b := by
  intro q mem
  constructor
  · intro yes
    apply Classical.byContradiction
    intro no
    obtain ⟨p,hp,ap,bp⟩ := distinguish qs a b q mem yes no
    exact bp ((h p hp).mp ap)
  · intro yes
    apply Classical.byContradiction
    intro no
    obtain ⟨p,hp,bp,ap⟩ := distinguish qs b a q mem yes no
    exact ap ((h p hp).mpr bp)

theorem mandatory (qs : List (I → Prop)) (chosen : (I → Prop) → Prop)
    (legal : ∀ q, chosen q → q ∈ qs)
    (enough : ∀ a b, Same chosen a b → Same (fun p => p ∈ qs) a b)
    (q : I → Prop) (essential : Necessary qs q) : chosen q := by
  obtain ⟨mem,i,qi,mx⟩ := essential
  let b := fun j => q j ∨ j = i
  apply Classical.byContradiction
  intro absent
  have eq : Same chosen q b := by
    intro p hp
    constructor
    · intro qp
      have pi : p i := Classical.byContradiction fun missing =>
        absent ((mx p (legal p hp) qp missing) ▸ hp)
      intro j hj
      rcases hj with h | h
      · exact qp j h
      · exact h.symm ▸ pi
    · exact fun bp j hj => bp j (.inl hj)
  have bq := (enough q b eq q mem).mp (fun _ hj => hj)
  exact qi (bq i (.inr rfl))

-- Under a downward closed test policy, each legal deficit is a class.
-- All the illegal deficits together contribute at most one further class.
theorem classes (qs : List (I → Prop))
    (down : ∀ a q, q ∈ qs → Fits a q → a ∈ qs) (a b : I → Prop) :
    Same (fun q => q ∈ qs) a b ↔ a = b ∨ (a ∉ qs ∧ b ∉ qs) := by
  constructor
  · intro h
    by_cases ma : a ∈ qs
    · have ba := (h a ma).mp (fun _ x => x)
      have mb := down b a ma ba
      have ab := (h b mb).mpr (fun _ x => x)
      exact .inl (funext (fun j => propext ⟨ab j, ba j⟩))
    · refine .inr ⟨ma, ?_⟩
      intro mb
      exact ma (down a b mb ((h b mb).mpr (fun _ x => x)))
  · rintro (eq | ⟨na,nb⟩) q mq
    · subst b
      exact Iff.rfl
    · exact ⟨fun aq => (na (down a q mq aq)).elim,
             fun bq => (nb (down b q mq bq)).elim⟩

theorem maximalProper (qs : List (I → Prop)) (q : I → Prop)
    (mem : q ∈ qs) (proper : ∃ i, ¬ q i)
    (maximal : ∀ p ∈ qs, Fits q p → p = q) : Necessary qs q := by
  obtain ⟨i,hi⟩ := proper
  exact ⟨mem,i,hi,fun p hp qp _ => maximal p hp qp⟩

#print axioms response
#print axioms accumulate
#print axioms trans
#print axioms extend
#print axioms distinguish
#print axioms sufficient
#print axioms mandatory
#print axioms classes
#print axioms maximalProper

-- In a sequential experiment the cap resets after each step. All singleton
-- activations are available. One-step observational equality may fail to propagate.
def Run (a : I → Prop) : List I → (I → Prop)
  | [] => a
  | j :: js => Run (LeftAfter a (fun k => k = j)) js

theorem missingAfter (a : I → Prop) (xs : List I) (i : I) :
    Run a xs i ↔ a i ∧ i ∉ xs := by
  induction xs generalizing a with
  | nil => simp [Run]
  | cons x xs ih =>
    simp only [Run, ih, LeftAfter, List.mem_cons, not_or, and_assoc]

theorem closedRun {M : Type} (enc : (I → Prop) → M)
    (closed : ∀ a b, enc a = enc b → ∀ i,
      enc (LeftAfter a (fun k => k = i)) = enc (LeftAfter b (fun k => k = i)))
    (a b : I → Prop) (same : enc a = enc b) (xs : List I) :
    enc (Run a xs) = enc (Run b xs) := by
  induction xs generalizing a b with
  | nil => exact same
  | cons i _ ih => exact ih _ _ (closed a b same i)

theorem readOne (points : List I) (covers : ∀ j, j ∈ points)
    (a : I → Prop) (i : I) :
    (∀ j, ¬ Run a (points.filter (fun k => decide (k ≠ i))) j) ↔ ¬ a i := by
  constructor
  · intro h ai
    apply h i
    exact (missingAfter _ _ _).mpr ⟨ai, by simp⟩
  · intro h j hj
    obtain ⟨aj,avoid⟩ := (missingAfter _ _ _).mp hj
    by_cases e : j = i
    · subst j; exact h aj
    · exact avoid (List.mem_filter.mpr ⟨covers j, by simp [e]⟩)

theorem exactRepeat {M : Type} (points : List I) (covers : ∀ j, j ∈ points)
    (enc : (I → Prop) → M)
    (lamp : ∀ a b, enc a = enc b → ((∀ i, ¬ a i) ↔ (∀ i, ¬ b i)))
    (closed : ∀ a b, enc a = enc b → ∀ i,
      enc (LeftAfter a (fun k => k = i)) = enc (LeftAfter b (fun k => k = i)))
    (a b : I → Prop) (same : enc a = enc b) : a = b := by
  funext i
  apply propext
  have h := closedRun enc closed a b same (points.filter (fun k => decide (k ≠ i)))
  have neg := (readOne points covers a i).symm.trans
    ((lamp _ _ h).trans (readOne points covers b i))
  exact ⟨fun ai => Classical.byContradiction (fun bn => neg.mpr bn ai),
         fun bi => Classical.byContradiction (fun an => neg.mp an bi)⟩

#print axioms missingAfter
#print axioms closedRun
#print axioms readOne
#print axioms exactRepeat

end Case03
