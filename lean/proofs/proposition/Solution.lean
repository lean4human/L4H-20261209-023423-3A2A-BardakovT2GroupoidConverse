import Target

universe u

private def counterexample (x y z : ULift.{u} Bool) : ULift.{u} Bool :=
  ⟨Bool.xor y.down (x.down && z.down)⟩

private theorem counterexample_is_solution :
    BardakovT2GroupoidConverse.IsElementary2Solution counterexample.{u} := by
  rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ ⟨a⟩ ⟨b⟩ ⟨c⟩
  cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases c <;> rfl

private theorem counterexample_no_factorization
    (circ dot : ULift.{u} Bool → ULift.{u} Bool → ULift.{u} Bool)
    (recover : ∀ x y z, counterexample x y z = dot x (circ y z)) : False := by
  -- These pairs give the always-false, always-true, and identity slices.
  have h00 : ∀ x, dot x (circ ⟨false⟩ ⟨false⟩) = ⟨false⟩ := by
    rintro ⟨x⟩
    cases x <;> exact (recover _ ⟨false⟩ ⟨false⟩).symm
  have h10 : ∀ x, dot x (circ ⟨true⟩ ⟨false⟩) = ⟨true⟩ := by
    rintro ⟨x⟩
    cases x <;> exact (recover _ ⟨true⟩ ⟨false⟩).symm
  have h01 : ∀ x, dot x (circ ⟨false⟩ ⟨true⟩) = x := by
    rintro ⟨x⟩
    cases x <;> exact (recover _ ⟨false⟩ ⟨true⟩).symm
  have h00_10 : circ ⟨false⟩ ⟨false⟩ ≠ circ ⟨true⟩ ⟨false⟩ := by
    intro equal
    have h := h00 ⟨false⟩
    rw [equal, h10] at h
    cases h
  have h00_01 : circ ⟨false⟩ ⟨false⟩ ≠ circ ⟨false⟩ ⟨true⟩ := by
    intro equal
    have h := h00 ⟨true⟩
    rw [equal, h01] at h
    cases h
  have h10_01 : circ ⟨true⟩ ⟨false⟩ ≠ circ ⟨false⟩ ⟨true⟩ := by
    intro equal
    have h := h10 ⟨false⟩
    rw [equal, h01] at h
    cases h
  clear h00 h10 h01 recover
  generalize circ ⟨false⟩ ⟨false⟩ = a at h00_10 h00_01
  generalize circ ⟨true⟩ ⟨false⟩ = b at h00_10 h10_01
  generalize circ ⟨false⟩ ⟨true⟩ = c at h00_01 h10_01
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨c⟩ := c
  cases a <;> cases b <;> cases c <;> contradiction

/-- The elementary solution with middle coordinate `y XOR (x AND z)`
cannot come from Proposition 9.10, even without the five axioms. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro universal
  obtain ⟨_, circ, _, dot, _, recover⟩ :=
    universal (ULift Bool) counterexample counterexample_is_solution
  exact counterexample_no_factorization circ dot recover
