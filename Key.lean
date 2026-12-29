import Std

/- Two labelled excursions after both tokens have left the hub.
   true means the first token arrived earlier (relevant on collision).
   A move removes a head of its remaining itinerary and gives priority
   to the stationary token. No move after the first return is needed. -/
namespace Excursion
variable {α : Type}

inductive Wins : Bool → List α → List α → Prop
  | done (b : Bool) (x : α) (p : List α) : Wins b (x :: p) []
  | left {b x y p q} : (b = true ∨ x ≠ y) →
      Wins false p (y :: q) → Wins b (x :: p) (y :: q)
  | right {b x y p q} : (b = false ∨ x ≠ y) →
      Wins true (x :: p) q → Wins b (x :: p) (y :: q)

def barrier (b : Bool) (p q : List α) : Prop :=
  p.Sublist (if b then q else q.tail)

theorem sound {b : Bool} {p q : List α} (h : Wins b p q) : ¬ barrier b p q := by
  induction h with
  | done b x p => cases b <;> simp [barrier]
  | @left b x y p q _ _ ih =>
    intro hs
    apply ih
    cases b
    · exact (List.sublist_cons_self x p).trans hs
    · change (x :: p).Sublist (y :: q) at hs
      rcases List.sublist_cons_iff.mp hs with h' | ⟨r, he, hr⟩
      · exact (List.sublist_cons_self x p).trans h'
      · cases he; exact hr
  | @right b x y p q ok _ ih =>
    intro hs
    apply ih
    cases b
    · exact hs
    · change (x :: p).Sublist (y :: q) at hs
      rcases List.sublist_cons_iff.mp hs with h' | ⟨r, he, hr⟩
      · exact h'
      · cases he; simp at ok

theorem greedy (p q : List α) (h : ¬ p.Sublist q) : Wins true p q := by
  induction q generalizing p with
  | nil =>
    cases p with
    | nil => simp at h
    | cons x p => exact .done _ _ _
  | cons y q ih =>
    cases p with
    | nil => simp at h
    | cons x p =>
      by_cases e : x = y
      · subst y
        have hp : ¬ p.Sublist q := fun s => h (s.cons_cons x)
        cases p with
        | nil => simp at hp
        | cons z p =>
          exact .left (.inl rfl) (.right (.inl rfl) (ih _ hp))
      · exact .right (.inr e) (ih _ (fun s => h (s.cons y)))

theorem overtake (p q : List α) : Wins true p q ↔ ¬ p.Sublist q :=
  ⟨fun w => sound w, greedy p q⟩
end Excursion

#print axioms Excursion.overtake

/- A column is repeated on rows 0,...,n-1. A fixed token is a
   column with only index 0. The offsets count complete circuits of
   the primitive itinerary, not individual FIFO steps. -/
namespace Lift
variable {C : Type}

structure Data (C : Type) where
  fixed : C → Prop
  before : Bool → C → C → Ordering → Nat
  allowed : C → Nat → Prop

def live (D : Data C) (n : Nat) (c : C) (i : Nat) :=
  i < n ∧ (D.fixed c → i = 0)

def cmp (i j : Nat) : Ordering :=
  if i < j then .lt else if i = j then .eq else .gt

def valid (D : Data C) (n : Nat) (L : C → Nat → Nat) :=
  (∀ c i, live D n c i → D.allowed c (L c i)) ∧
  (∀ c i d j, live D n c i → live D n d j →
    L c i + D.before true c d (cmp i j) =
    L d j + D.before false c d (cmp i j))

def compress (m i : Nat) := if i = 0 then 0 else if i < m then 1 else 2

theorem small {D : Data C} {n : Nat} {c : C} {i : Nat} (m : Nat)
    (hi : live D n c i) : live D 3 c (compress m i) := by
  constructor
  · unfold compress; repeat' first | omega | split
  · intro hc; simp [hi.2 hc, compress]

theorem order (i j : Nat) :
    cmp (compress (max i j) i) (compress (max i j) j) = cmp i j := by
  unfold cmp compress
  repeat' first | rfl | omega | split

theorem uniform {D : Data C} {L : C → Nat → Nat} (h : valid D 3 L)
    (c : C) (m i : Nat) {n : Nat} (hi : live D n c i) :
    L c (compress m i) = L c (compress 0 i) := by
  have hz : live D 3 c 0 := ⟨by decide, fun _ => rfl⟩
  have a := h.2 c (compress m i) c 0 (small m hi) hz
  have b := h.2 c (compress 0 i) c 0 (small 0 hi) hz
  have e : cmp (compress m i) 0 = cmp (compress 0 i) 0 := by
    unfold cmp compress; repeat' first | rfl | omega | split
  rw [e] at a
  omega

theorem threeRows (D : Data C) :
    (∃ L, valid D 3 L) ↔ (∀ n, ∃ L, valid D n L) := by
  constructor
  · rintro ⟨L,h⟩ n
    refine ⟨fun c i => L c (compress 0 i), ?_, ?_⟩
    · exact fun c i hi => h.1 c _ (small 0 hi)
    · intro c i d j hi hj
      have a := h.2 c _ d _ (small (max i j) hi) (small (max i j) hj)
      rw [order, uniform h c _ _ hi, uniform h d _ _ hj] at a
      exact a
  · exact fun h => h 3
end Lift
#print axioms Lift.threeRows

/- Named routing and the moving-cut rule. A message consists of a
   name and a site. Altering names by a partial map can erase whole
   histories. Pop precedes push even when the queues agree. -/
namespace Routing
variable {Q S N M : Type} [DecidableEq Q]
abbrev Config (Q S N : Type) := Q → List (N × S)
abbrev Edge (Q S : Type) := Q → S → Q → S → Prop

def setQ (c : Config Q S N) (i : Q) (l : List (N × S)) : Config Q S N :=
  fun k => if k = i then l else c k

def push (c : Config Q S N) (j : Q) (p : N × S) : Config Q S N :=
  setQ c j (c j ++ [p])

inductive Run (E : Edge Q S) : Config Q S N → Config Q S N → Prop
  | refl (c) : Run E c c
  | snoc {a c i j x s t l} : Run E a c →
      c i = (x,s) :: l → E i s j t →
      Run E a (push (setQ c i l) j (x,t))

theorem compose {E : Edge Q S} {a b c : Config Q S N}
    (f : Run E a b) (g : Run E b c) : Run E a c := by
  induction g with
  | refl => exact f
  | snoc _ h e ih => exact .snoc ih h e

def lower (f : N → Option M) (p : N × S) : Option (M × S) :=
  (f p.1).map (fun y => (y,p.2))

def project (f : N → Option M) (c : Config Q S N) : Config Q S M :=
  fun i => (c i).filterMap (lower f)

theorem set_project (f : N → Option M) (c : Config Q S N)
    (i : Q) (l : List (N × S)) :
    project f (setQ c i l) = setQ (project f c) i (l.filterMap (lower f)) := by
  funext k; by_cases e : k = i <;> simp [setQ, project, e]

theorem projectRun {E : Edge Q S} {a b : Config Q S N}
    (f : N → Option M) (h : Run E a b) :
    Run E (project f a) (project f b) := by
  induction h with
  | refl => exact .refl _
  | @snoc c i j x s t l _ head edge ih =>
    cases hx : f x with
    | none =>
      have eq : project f (push (setQ c i l) j (x,t)) = project f c := by
        funext k
        by_cases ki : k = i <;> by_cases kj : k = j
        · subst k; subst j; simp [project, push, setQ, head, lower, hx]
        · subst k; simp [project, push, setQ, head, lower, hx, kj]
        · subst k; simp [project, push, setQ, lower, hx, ki]
        · simp [project, push, setQ, kj, ki]
      rw [eq]; exact ih
    | some y =>
      have first : project f c i = (y,s) :: l.filterMap (lower f) := by
        simp [project, head, lower, hx]
      have eq : project f (push (setQ c i l) j (x,t)) =
          push (setQ (project f c) i (l.filterMap (lower f))) j (y,t) := by
        rw [← set_project]
        unfold push
        rw [set_project]
        simp [project, lower, hx]
      rw [eq]; exact .snoc ih first edge

abbrev Name (C : Type) := Option Nat × C

def window {C : Type} (offset len : Nat) : Name C → Option (Name C)
  | (none,c) => some (none,c)
  | (some i,c) => if offset ≤ i ∧ i < offset + len then
                      some (some (i-offset),c) else none

variable {C : Type}
def Coherent (H : Nat → Nat → Config Q S (Name C)) :=
  ∀ a b x y : Nat, project (window x (a+b)) (H (x+a) (b+y)) = H a b

theorem sweep {E : Edge Q S} {H : Nat → Nat → Config Q S (Name C)}
    (table : Coherent H)
    (mid : ∀ m, Run E (H m (m+1)) (H (m+1) m)) :
    ∀ n, Run E (H 0 n) (H n 0) := by
  have move (a b : Nat) : Run E (H a (b+1)) (H (a+1) b) := by
    have h := projectRun (window b (a+b+1)) (mid (a+b))
    have l := table a (b+1) b a
    have r := table (a+1) b b a
    rw [show a+(b+1) = a+b+1 by omega, show b+a = a+b by omega,
        show b+1+a = a+b+1 by omega] at l
    rw [show a+1+b = a+b+1 by omega, show b+(a+1) = a+b+1 by omega,
        show b+a = a+b by omega] at r
    rw [l,r] at h
    exact h
  have go (a b : Nat) : Run E (H a b) (H (a+b) 0) := by
    induction b generalizing a with
    | zero => exact .refl _
    | succ b ih =>
      rw [show a + b.succ = a+1+b by omega]
      exact compose (move a b) (ih (a+1))
  intro n
  simpa using go 0 n
end Routing

#print axioms Routing.projectRun
#print axioms Routing.sweep
