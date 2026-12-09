import Mathlib.Data.Bool.Basic

universe u

/-- The identity in arXiv:2206.08906v1, Corollary 9.3, for the middle
coordinate of an elementary solution of the tetrahedron equation. -/
def BardakovT2GroupoidConverse.IsElementary2Solution {X : Type u}
    (t : X → X → X → X) : Prop :=
  ∀ x y z a b c, t (t x y z) (t x a b) c = t x (t y a c) (t z b c)

/-- The five axioms of a second tetrahedral 4-groupoid in §9.3. Here
`slash` is the operation `/` and `dot` is the operation `.` in the paper. -/
def BardakovT2GroupoidConverse.IsT2Groupoid {X : Type u}
    (star circ slash dot : X → X → X) : Prop :=
  (∀ x y z, dot x (star y z) = star (dot x y) (dot x z)) ∧
  (∀ x y z, slash (circ x y) z = circ (slash x z) (slash y z)) ∧
  (∀ x y z w, circ (star x y) (star z w) = star (circ x z) (circ y w)) ∧
  (∀ x y z, slash (dot x y) z = dot x (slash y z)) ∧
  (∀ x y z, slash (star x y) z = dot x (circ y z))

/-- The question after Proposition 9.10, read as the converse of its
construction on the same carrier and for the given solution. -/
def wishpool_target_prop : Prop :=
  ∀ (X : Type u) (t : X → X → X → X),
    BardakovT2GroupoidConverse.IsElementary2Solution t →
    ∃ star circ slash dot : X → X → X,
      BardakovT2GroupoidConverse.IsT2Groupoid star circ slash dot ∧
        ∀ x y z, t x y z = dot x (circ y z)
