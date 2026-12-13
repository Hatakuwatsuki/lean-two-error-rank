import ArithmeticTensor
open Matrix TwoErrors

/- Two-error inequality with a nonzero divisible error. The crossing label has
two values. In the decomposition Y = (-Y) + 2Y + 0, the theorem still
forces rank(-Y) ≥ 2. -/
namespace Test
abbrev Side := Unit × Fin 2
def emb : Unit × Fin 2 ↪ Side := Function.Embedding.refl _
noncomputable def Y : Matrix Side Side ℝ := shared emb emb

lemma bit (i j : Side) : Y i j = 0 ∨ Y i j = 1 := by
  classical
  simp only [Y,shared,Matrix.of_apply]
  split <;> simp

example : 2 ≤ (-Y).rank := by
  have hz : Dyadic 0 (-Y) := by
    intro i j
    rcases bit i j with h|h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩
  have hg : Multiple 1 (Y+Y) := by
    intro i j
    rcases bit i j with h|h
    · exact ⟨0,by simp [h]⟩
    · exact ⟨1,by norm_num [h]⟩
  have h : shared emb emb = -Y+(Y+Y)+0 := by change Y = _; abel
  have hE : frob (0 : Matrix Side Side ℝ) ≤ 0 * frob (shared emb emb) := by
    simp [frob, energy]
  have H := robust_cut_rank emb emb (by decide : 1 ≤ 1) (le_refl (0:ℝ))
    (by norm_num) h hz hg hE
  rw [shared_rank] at H
  norm_num [Real.logb] at H
  exact_mod_cast H
end Test

/- A nonzero norm error and a nonzero divisible error at once.
   One crossing value, Y = 1 = -3/2 + 2 + 1/2. -/
namespace BothErrors
open scoped Classical
abbrev I := Unit × Unit
def emb : Unit × Unit ↪ I := Function.Embedding.refl _
noncomputable def C (x : ℂ) : Matrix I I ℂ := Matrix.of fun _ _ => x

example : ((liftC (shared emb emb)).rank : ℝ) * (1-(1/2:ℝ)^2) *
    ((1:ℝ) - Real.logb 2 (1+(1/2) / Real.sqrt (1-(1/2)^2))) / (1+1) ≤
    ((C (-3/2)).rank : ℝ) := by
  have y : liftC (shared emb emb) = C 1 := by
    ext ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
    simp [C, liftC, shared, emb]
  have h : liftC (shared emb emb) = C (-3/2) + C 2 + C (1/2) := by
    rw [y]
    ext i j
    norm_num [C]
  have hz : ∀ i j, ∃ k : ℤ, (2:ℂ)^1 * C (-3/2) i j = k :=
    fun _ _ => ⟨-3, by norm_num [C]⟩
  have hg : ∀ i j, ∃ k : ℤ, C 2 i j = (2:ℂ)^1 * k :=
    fun _ _ => ⟨1, by norm_num [C]⟩
  have hE : normF (C (1/2)) ≤ 1/2 * normF (liftC (shared emb emb)) := by
    rw [y]
    norm_num [normF, I, C, Fintype.sum_prod_type, Complex.norm_ofNat, Real.sqrt_sq]
    norm_num [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
  simpa using complex_cut_rank emb emb (by decide : 1 ≤ 1)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h hz hg hE
end BothErrors
