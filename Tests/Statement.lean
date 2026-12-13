import ArithmeticTensor

/- A separate interface test. Use fractions, explicit sums and the paper's
   factor order. Keep this statement stable when refactoring the library. -/
open TwoErrors Matrix
open scoped Classical
section
variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (P U : A → Type) (Q V : B → Type) (L R X : J → Type)
variable [∀ a, Nonempty (P a)] [∀ b, Nonempty (Q b)]
  [∀ j, Nonempty (L j)] [∀ j, Nonempty (R j)]
variable [∀ a, Fintype (U a)] [∀ b, Fintype (V b)] [∀ j, Fintype (X j)]
variable [∀ a, Fintype (P a)] [∀ b, Fintype (Q b)] [∀ j, Fintype (L j)]
  [∀ j, Fintype (R j)] [∀ a, Nonempty (U a)] [∀ b, Nonempty (V b)]

example (Y Z G E : Matrix (Slots P U × Slots L X) (Slots Q V × Slots R X) ℂ)
    (b q : ℕ) (ε : ℝ) (hq : q ≥ 1) (he : 0 ≤ ε) (he' : ε < 1)
    (hy : Y = liftC (diagonalProduct P U Q V L R X))
    (h : Y = Z + G + E)
    (hz : ∀ i j, ∃ z : ℤ, Z i j = (z : ℂ) / 2^b)
    (hg : ∀ i j, ∃ g : ℤ, G i j = (g : ℂ) * 2^q)
    (hE : Real.sqrt (∑ i, ∑ j, ‖E i j‖^2) ≤ ε * Real.sqrt (∑ i, ∑ j, ‖Y i j‖^2)) :
    (Z.rank : ℝ) ≥ (1 - ε^2) * Y.rank *
      (((q : ℝ) - Real.logb 2 (1 + ε / Real.sqrt (1 - ε^2))) / (q + b : ℝ)) := by
  subst Y
  rw [← mul_div_assoc, mul_comm (1 - ε^2)]
  refine theorem_2_1 P U Q V L R X (b := b) hq he he' h ?_ ?_ hE
  · intro i j
    obtain ⟨z, e⟩ := hz i j
    exact ⟨z, by rw [e, mul_div_cancel₀ _ (pow_ne_zero b (by norm_num : (2:ℂ) ≠ 0))]⟩
  · intro i j
    obtain ⟨g, e⟩ := hg i j
    exact ⟨g, e.trans (mul_comm _ _)⟩
end
