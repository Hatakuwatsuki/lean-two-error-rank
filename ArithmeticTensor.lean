import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

import Mathlib.Algebra.Order.Star.Real

/-!
# Arithmetic tensor geometry: two-error cut rank

Formalization of the result labelled thm:robust-cut-rank (Theorem 2.1)
in OpenAI, Arithmetic tensor geometry, December 11 2026 edition.
Also proves the two-site stability estimate from Theorem 1.1.
The general planar spectral existence and stability theorem is not asserted.

The proof uses only Mathlib. All index types are finite, with arbitrary
multiplicities on each side of the cut. It does not assume invertibility,
a bound on G, or any of the unformalized general tensor estimates.
-/
open Matrix Finset Module
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace TwoErrors
set_option maxHeartbeats 1900000

/-! ## Minors -/
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Select a full-rank square submatrix using a row basis, then a column basis. -/
theorem fullMinor (A : Matrix ι κ ℝ) :
    ∃ (f : Fin A.rank → ι) (g : Fin A.rank → κ),
      Function.Injective f ∧ Function.Injective g ∧ (A.submatrix f g).det ≠ 0 := by
  classical
  obtain ⟨U, r, hr, hspan, hind⟩ := exists_linearIndependent' ℝ A.row
  let _ := Fintype.ofInjective r hr
  let B := A.submatrix r id
  have hB : B.rank = A.rank := by
    rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row]
    exact congrArg (fun p : Submodule ℝ (κ → ℝ) => finrank ℝ p) hspan
  have hu : Fintype.card U = A.rank := (LinearIndependent.rank_matrix (M := B) hind).symm.trans hB
  obtain ⟨V, c, hc, hspan', hind'⟩ := exists_linearIndependent' ℝ B.col
  let _ := Fintype.ofInjective c hc
  let C := B.submatrix id c
  have hC : C.rank = B.rank := by
    rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
    exact congrArg (fun p : Submodule ℝ (U → ℝ) => finrank ℝ p) hspan'
  have hv : Fintype.card V = A.rank := by
    rw [← hB, ← hC, ← rank_transpose]
    exact (LinearIndependent.rank_matrix (M := Cᵀ) hind').symm
  let u := (Fintype.equivFinOfCardEq hu).symm
  let v := (Fintype.equivFinOfCardEq hv).symm
  refine ⟨r ∘ u, c ∘ v, hr.comp u.injective, hc.comp v.injective, ?_⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
  let e := LinearEquiv.funCongrLeft ℝ ℝ u
  have hh := (hind'.comp v v.injective).map' e.toLinearMap e.ker
  exact hh

/-- Only rows selected from Z can discount the power of two. -/
theorem mixed_card [DecidableEq ι] (Z G : Matrix ι ι ℝ) (s : Finset ι)
    (h : (Matrix.of (s.piecewise Z.row G.row)).det ≠ 0) : s.card ≤ Z.rank := by
  have hi := Matrix.linearIndependent_rows_of_det_ne_zero h
  have hs : LinearIndependent ℝ (Z.row ∘ (Subtype.val : s → ι)) := by
    convert hi.comp (Subtype.val : s → ι) Subtype.val_injective using 1
    ext i j
    simp [Matrix.row, Function.comp_apply, Finset.piecewise, i.property]
    rfl
  have hr := LinearIndependent.rank_matrix (M := Z.submatrix (Subtype.val : s → ι) id) hs
  simpa [hr] using Z.rank_submatrix_le (Subtype.val : s → ι) id
end

/-! ## Energy -/
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Squared Frobenius norm. -/
def energy (A : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, (A i j)^2

lemma subsum {U V : Type} [Fintype U] [Fintype V] (f : U → V)
    (hf : Function.Injective f) (a : V → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i, a (f i) ≤ ∑ j, a j := by
  classical
  rw [← sum_image (f := a) hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => ha i)

lemma subenergy {U V : Type} [Fintype U] [Fintype V] (A : Matrix ι κ ℝ)
    {r : U → ι} {c : V → κ} (hr : Function.Injective r) (hc : Function.Injective c) :
    energy (A.submatrix r c) ≤ energy A := by
  unfold energy
  refine le_trans ?_ (subsum r hr (fun i => ∑ j, (A i j)^2) (by intro; positivity))
  exact sum_le_sum fun i _ => subsum c hc (fun j => (A (r i) j)^2) (fun _ => sq_nonneg _)

lemma rank_loss [DecidableEq ι] (B E : Matrix ι ι ℝ) (h : B + E = 1) :
    (Fintype.card ι : ℝ) ≤ (B.rank : ℝ) + energy E := by
  let F := Matrix.toEuclideanLin B
  let K := LinearMap.ker F
  let b := stdOrthonormalBasis ℝ K
  let v := K.subtypeₗᵢ ∘ b
  have hv : Orthonormal ℝ v := b.orthonormal.comp_linearIsometry K.subtypeₗᵢ
  have hfix (k : Fin (finrank ℝ K)) : E *ᵥ (v k).ofLp = (v k).ofLp := by
    have h0 : B *ᵥ (v k).ofLp = 0 := by
      have hk : F (v k) = 0 := (b k).property
      simpa [F, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hk
    simpa [Matrix.add_mulVec, h0] using congrArg (fun M => M *ᵥ (v k).ofLp) h
  have hrow (i : ι) : ∑ k, (v k i)^2 ≤ ∑ j, (E i j)^2 := by
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (E i)
    have he (k : Fin (finrank ℝ K)) : ⟪v k, x⟫ = v k i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      exact congrFun (hfix k) i
    simpa [he, EuclideanSpace.norm_sq_eq, x, Real.norm_eq_abs] using
      (hv.sum_inner_products_le (s := univ) x)
  have hdim : (finrank ℝ K : ℝ) ≤ energy E := by
    have hsum := sum_le_sum (s := univ) (fun i _ => hrow i)
    rw [sum_comm] at hsum
    have he (k : Fin (finrank ℝ K)) : (∑ i, (v k i)^2) = 1 := by
      simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs] using
        (show ‖v k‖^2 = 1 by rw [hv.1 k, one_pow])
    simpa [he, energy] using hsum
  have hdim' : B.rank + finrank ℝ K = Fintype.card ι := by
    rw [B.rank_eq_finrank_range_toLin (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun ι ℝ).toBasis]
    exact (F.finrank_range_add_finrank_ker).trans finrank_euclideanSpace
  exact_mod_cast (show ((Fintype.card ι : ℕ) : ℝ) ≤ B.rank + energy E by
    rw [← hdim', Nat.cast_add]; linarith)
end

/-! ## Divisible -/
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Integer grid with mesh 2^(-b), expressed without division. -/
def Dyadic (b : ℕ) (Z : Matrix ι κ ℝ) := ∀ i j, ∃ z : ℤ, 2^b * Z i j = z
def Multiple (q : ℕ) (G : Matrix ι κ ℝ) := ∀ i j, ∃ z : ℤ, G i j = 2^q * z

variable [DecidableEq ι] {Z G : Matrix ι ι ℝ} {b q : ℕ}

/-- Clear the denominators in one term of the row expansion. -/
lemma mixed_int (hz : Dyadic b Z) (hg : Multiple q G) (s : Finset ι) :
    ∃ k : ℤ, ((2:ℝ)^b)^(Fintype.card ι) * (Matrix.of (s.piecewise Z.row G.row)).det =
      ((2:ℝ)^(q+b))^(Fintype.card ι - s.card) * k := by
  choose z hz' using hz
  choose g hg' using hg
  let A : Matrix ι ι ℤ := Matrix.of (s.piecewise z g)
  let d : ι → ℝ := fun i => if i ∈ s then 1 else 2^(q+b)
  let B := A.map (Int.cast : ℤ → ℝ)
  have he : (2:ℝ)^b • Matrix.of (s.piecewise Z.row G.row) = Matrix.of (fun i => d i • B i) := by
    ext i j
    by_cases hi : i ∈ s
    · simpa [B, A, d, hi, Matrix.row, Finset.piecewise] using hz' i j
    · simp [B, A, d, hi, Matrix.row, Finset.piecewise, hg' i j, pow_add]
      ring
  have hp : ∏ i, d i = ((2:ℝ)^(q+b))^(Fintype.card ι - s.card) := by
    have hd : d = (fun i => if i ∈ sᶜ then (2:ℝ)^(q+b) else 1) := by
      ext i; by_cases h : i ∈ s <;> simp [d,h]
    rw [hd, prod_ite_mem, univ_inter, prod_const, Finset.card_compl]
  refine ⟨A.det, ?_⟩
  rw [← Matrix.det_smul, he, ← hp, Int.cast_det]
  exact (Matrix.detRowAlternating.toMultilinearMap.map_smul_univ d B.row)

/-- A power of two divides the cleared determinant, not just its individual terms. -/
theorem det_denom (hz : Dyadic b Z) (hg : Multiple q G) :
    ∃ k : ℤ, ((2:ℝ)^b)^(Fintype.card ι) * (Z+G).det =
      ((2:ℝ)^(q+b))^(Fintype.card ι - Z.rank) * k := by
  let T (s : Finset ι) := (Matrix.of (s.piecewise Z.row G.row)).det
  have ex : (Z+G).det = ∑ s, T s :=
    Matrix.detRowAlternating.toMultilinearMap.map_add_univ Z.row G.row
  have each (s : Finset ι) : ∃ k : ℤ, ((2:ℝ)^b)^(Fintype.card ι) * T s =
      ((2:ℝ)^(q+b))^(Fintype.card ι - Z.rank) * k := by
    by_cases h : T s = 0
    · exact ⟨0, by simp [h]⟩
    have hcard := mixed_card Z G s h
    obtain ⟨k, hk⟩ := mixed_int hz hg s
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le
      (Nat.sub_le_sub_left hcard (Fintype.card ι))
    refine ⟨((2:ℤ)^(q+b))^a * k, ?_⟩
    rw [show ((2:ℝ)^b)^(Fintype.card ι) * T s = _ from hk, ha, pow_add]
    push_cast
    ring
  choose k hk using each
  exact ⟨∑ s, k s, by rw [ex, mul_sum]; simp_rw [hk]; rw [← mul_sum, Int.cast_sum]⟩

theorem det_lower (hz : Dyadic b Z) (hg : Multiple q G) (hd : (Z+G).det ≠ 0) :
    ((2:ℝ)^(q+b))^(Fintype.card ι - Z.rank) ≤ ((2:ℝ)^b)^(Fintype.card ι) * |(Z+G).det| := by
  obtain ⟨k, hk⟩ := det_denom hz hg
  have hn : k ≠ 0 := by
    intro hh
    rw [hh, Int.cast_zero, mul_zero] at hk
    exact mul_ne_zero (by positivity) hd hk
  have h1 : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have H := congrArg abs hk
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < ((2:ℝ)^b)^(Fintype.card ι)),
    abs_of_pos (by positivity : 0 < ((2:ℝ)^(q+b))^(Fintype.card ι - Z.rank))] at H
  rw [H]
  exact le_mul_of_one_le_right (by positivity) h1
end

/-! ## Upper -/
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma energy_diff (A B : Matrix ι κ ℝ) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha : energy A ≤ d) (hb : energy B ≤ c^2*d) :
    energy (A-B) ≤ (1+c)^2*d := by
  let x (p : ι × κ) := A p.1 p.2
  let y (p : ι × κ) := B p.1 p.2
  have ex : ∑ p, x p ^2 = energy A := by simp [x, energy, Fintype.sum_prod_type]
  have ey : ∑ p, y p ^2 = energy B := by simp [y, energy, Fintype.sum_prod_type]
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ x y
  rw [ex, ey] at h
  have ha0 : 0 ≤ energy A := by unfold energy; positivity
  have hsq : (∑ p, x p * y p)^2 ≤ (c*d)^2 := by
    refine h.trans ?_
    rw [mul_pow, sq d, ← mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_left hb ha0, mul_le_mul_of_nonneg_left ha
      (show 0 ≤ c^2*d by positivity)]
  have hxy : -(c*d) ≤ ∑ p, x p*y p := (abs_le.mp (le_of_sq_le_sq (by rw [sq_abs];exact hsq) (by positivity))).1
  have he : energy (A-B) = energy A + energy B - 2 * ∑ p, x p*y p := by
    rw [← ex, ← ey, ← sum_add_distrib, mul_sum, ← sum_sub_distrib]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [x,y,Matrix.sub_apply]
    ring
  rw [he]
  linarith

lemma det_upper [DecidableEq ι] [Nonempty ι] (A : Matrix ι ι ℝ)
    {C : ℝ} (hc : 0 ≤ C) (h : energy A ≤ C^2 * Fintype.card ι) :
    |A.det| ≤ C ^ Fintype.card ι := by
  let B := Aᴴ * A
  have hb : B.PosSemidef := posSemidef_conjTranspose_mul_self A
  let ev := hb.isHermitian.eigenvalues
  have hsum : ∑ i, ev i = energy A := by
    have he : B.trace = energy A := by
      simp only [B, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, star_trivial, energy, sq]
      rw [sum_comm]
    simpa [ev] using hb.isHermitian.trace_eq_sum_eigenvalues.symm.trans he
  have hprod : ∏ i, ev i = A.det^2 := by
    have he : B.det = A.det^2 := by simp [B, Matrix.det_mul, sq]
    simpa [ev] using hb.isHermitian.det_eq_prod_eigenvalues.symm.trans he
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  have hgm := Real.geom_mean_le_arith_mean univ (fun _ : ι => (1:ℝ)) ev
    (by intros; norm_num) (by simpa using hn) (fun i _ => hb.eigenvalues_nonneg i)
  have h1 : (A.det^2) ^ ((Fintype.card ι : ℝ)⁻¹) ≤ C^2 := by
    apply le_trans _ ((div_le_iff₀ hn).mpr h : energy A / Fintype.card ι ≤ C^2)
    simpa only [Real.rpow_one, sum_const, card_univ, nsmul_eq_mul, mul_one,
      one_mul, hprod, hsum] using hgm
  have h2 := pow_le_pow_left₀ (by positivity) h1 (Fintype.card ι)
  rw [Real.rpow_inv_natCast_pow (sq_nonneg _) Fintype.card_ne_zero, ← pow_mul, mul_comm 2,
    pow_mul] at h2
  exact le_of_sq_le_sq (by rw [sq_abs];exact h2) (by positivity)

lemma restricted_one [DecidableEq ι] {r c : κ → ι} (hc : Function.Injective c) :
    energy ((1 : Matrix ι ι ℝ).submatrix r c) ≤ Fintype.card κ := by
  have he (i : κ) : ∑ j, ((1 : Matrix ι ι ℝ) (r i) (c j))^2 ≤ 1 := by
    have H := subsum c hc (fun j => ((1 : Matrix ι ι ℝ) (r i) j)^2) (fun _ => sq_nonneg _)
    simpa [Matrix.one_apply] using H
  simpa [energy] using sum_le_sum (s := univ) (fun i _ => he i)
end

/-! ## Compare -/
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Compare the divisibility estimate with a uniform upper bound on the minor. -/
lemma compare [DecidableEq ι] {Z G : Matrix ι ι ℝ} {b q : ℕ} {C : ℝ}
    (hz : Dyadic b Z) (hg : Multiple q G) (hd : (Z+G).det ≠ 0)
    (hc : 0 < C) (hu : |(Z+G).det| ≤ C^Fintype.card ι) :
    (Fintype.card ι : ℝ) * (q - Real.logb 2 C) ≤ Z.rank * ((q : ℝ) + b) := by
  have H := (det_lower hz hg hd).trans (mul_le_mul_of_nonneg_left hu (by positivity))
  have H' := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) H
  rw [Real.logb_mul (by positivity) (by positivity)] at H'
  simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ)<2),
    Nat.cast_sub Z.rank_le_card_width, Nat.cast_add, mul_one] at H'
  linarith

def factor (b q : ℕ) (ε : ℝ) : ℝ :=
  (1-ε^2) * ((q : ℝ) - Real.logb 2 (1 + ε / Real.sqrt (1 - ε^2))) / (q+b : ℝ)

lemma fraction {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1) {r s : ℝ}
    (hs : r ≤ s + ε^2*r) :
    ε^2*r ≤ (ε / Real.sqrt (1 - ε^2))^2 * s := by
  have h0 : 0 < 1-ε^2 := by nlinarith
  rw [div_pow, Real.sq_sqrt h0.le, div_mul_eq_mul_div, le_div_iff₀ h0]
  nlinarith [mul_le_mul_of_nonneg_left (show r*(1-ε^2) ≤ s by linarith) (sq_nonneg ε)]

lemma finish {ε r s R : ℝ} {b q : ℕ} (hq : 1 ≤ q) (hR : 0 ≤ R)
    (hr : 0 ≤ r) (he : 0 ≤ ε) (he' : ε < 1)
    (hl : r ≤ s + ε^2*r)
    (h : s*((q:ℝ)-Real.logb 2 (1+ε / Real.sqrt (1-ε^2))) ≤ R*((q:ℝ)+b)) :
    r * factor b q ε ≤ R := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hpos : 0 < (q:ℝ)+b := by positivity
  unfold factor
  rw [← mul_div_assoc, div_le_iff₀ hpos, ← mul_assoc]
  by_cases hp : 0 ≤ (q:ℝ) - Real.logb 2 (1 + ε / Real.sqrt (1-ε^2))
  · exact (mul_le_mul_of_nonneg_right (by linarith : r*(1-ε^2) ≤ s) hp).trans h
  · exact (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg hr (show 0 ≤ 1-ε^2 by nlinarith)) (le_of_not_ge hp)).trans (by positivity)
end

/-! ## Identity -/
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {b q : ℕ} {ε : ℝ}

theorem identity_bound [DecidableEq ι] {Z G E : Matrix ι ι ℝ}
    (hq : 1 ≤ q) (he : 0 ≤ ε) (he' : ε < 1)
    (hz : Dyadic b Z) (hg : Multiple q G)
    (h : Z+G+E=1) (hE : energy E ≤ ε^2 * Fintype.card ι) :
    (Fintype.card ι : ℝ) * factor b q ε ≤ Z.rank := by
  let B := Z+G
  by_cases h0 : Fintype.card ι = 0
  · simp [h0]
  have hr : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  have hl : (Fintype.card ι : ℝ) ≤ B.rank + ε^2 * Fintype.card ι :=
    (rank_loss B E h).trans (add_le_add_right hE _)
  have hs : 0 < (B.rank : ℝ) := by
    have h1 : 0 < 1-ε^2 := by nlinarith
    nlinarith [mul_pos h1 hr]
  have hn : 0 < B.rank := by exact_mod_cast hs
  let _ : Nonempty (Fin B.rank) := ⟨⟨0,hn⟩⟩
  obtain ⟨r,c,hr',hc',hd⟩ := fullMinor B
  let δ := ε / Real.sqrt (1-ε^2)
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have H : energy (B.submatrix r c) ≤ (1+δ)^2 * Fintype.card (Fin B.rank) := by
    have hb : B = 1-E := eq_sub_of_add_eq h
    have heq : B.submatrix r c =
        (1 : Matrix ι ι ℝ).submatrix r c - E.submatrix r c := by
      exact congrArg (fun M : Matrix ι ι ℝ => M.submatrix r c) hb
    rw [heq]
    apply energy_diff _ _ hδ (by positivity) (restricted_one hc')
    rw [Fintype.card_fin]
    exact (subenergy E hr' hc').trans (hE.trans (fraction he he' hl))
  have hu := det_upper _ (by positivity : 0 ≤ 1+δ) H
  have hz' : Dyadic b (Z.submatrix r c) := fun i j => hz _ _
  have hg' : Multiple q (G.submatrix r c) := fun i j => hg _ _
  have hc := compare hz' hg' hd (by positivity : 0 < 1+δ) hu
  rw [Fintype.card_fin] at hc
  exact (finish hq (by positivity) hr.le he he' hl hc).trans
    (Nat.cast_le.mpr (Z.rank_submatrix_le r c))
end

/-! ## Cut -/
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open scoped Classical
variable {α β m n : Type} [Fintype α] [Fintype β] [Fintype m] [Fintype n]
variable (r : α × ι ↪ m) (c : β × ι ↪ n)

/-- α and β index the internal choices on the two sides of a cut.
ι indexes the crossing assignments. Embeddings allow all permutations
as well as additional rows/columns of inconsistent labels. -/
def shared : Matrix m n ℝ :=
  Matrix.of fun x y => if ∃ a b k, r (a,k) = x ∧ c (b,k) = y then 1 else 0

def atRow (a : α) : ι → m := fun i => r (a,i)

omit [Fintype ι] [Fintype α] [Fintype m] in
lemma atRow_inj (a : α) : Function.Injective (atRow r a) :=
  fun _ _ h => (Prod.mk.inj (r.injective h)).2

omit [Fintype m] [Fintype n] in
@[simp] lemma shared_entry [DecidableEq ι] (a : α) (b : β) (i j : ι) :
    shared r c (r (a,i)) (c (b,j)) = (1 : Matrix ι ι ℝ) i j := by
  simp [shared, Matrix.one_apply, Prod.mk.injEq, eq_comm]

omit [Fintype m] [Fintype n] in
lemma block_one [DecidableEq ι] (a : α) (b : β) :
    (shared r c).submatrix (atRow r a) (atRow c b) = 1 := by
  ext i j; exact shared_entry r c a b i j

omit [Fintype m] in
lemma shared_rank [Nonempty α] [Nonempty β] : (shared r c).rank = Fintype.card ι := by
  classical
  apply le_antisymm
  · let L : Matrix m ι ℝ := Matrix.of
      (Function.extend r (fun p i => (1 : Matrix ι ι ℝ) p.2 i) 0)
    let R : Matrix ι n ℝ := Matrix.of fun i =>
      Function.extend c (fun p => (1 : Matrix ι ι ℝ) i p.2) 0
    have h : shared r c = L * R := by
      ext x y
      by_cases hx : ∃ p, r p = x
      · obtain ⟨⟨a,i⟩,rfl⟩ := hx
        by_cases hy : ∃ p, c p = y
        · obtain ⟨⟨b,j⟩,rfl⟩ := hy
          rw [shared_entry]
          simpa only [Matrix.mul_apply,L,R,Matrix.of_apply,r.injective.extend_apply,
            c.injective.extend_apply] using
            (congrArg (fun A : Matrix ι ι ℝ => A i j) (one_mul (1 : Matrix ι ι ℝ))).symm
        · simp [shared,Matrix.mul_apply,R,Function.extend_apply' _ _ _ hy]
          exact fun b h => hy ⟨(b,i),h⟩
      · have h0 : ¬ ∃ a b k, r (a,k) = x ∧ c (b,k) = y :=
          fun ⟨a,_,k,h,_⟩ => hx ⟨(a,k),h⟩
        simp [shared,h0,Matrix.mul_apply,L,Function.extend_apply' _ _ _ hx]
    rw [h]
    exact (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
  · let a := Classical.arbitrary α
    let b := Classical.arbitrary β
    simpa [block_one] using (shared r c).rank_submatrix_le (atRow r a) (atRow c b)

lemma shared_energy : energy (shared r c) =
    ∑ _ : α, ∑ _ : β, (Fintype.card ι : ℝ) := by
  classical
  have hx (x : m) (h : x ∉ Set.range r) (y : n) : shared r c x y = 0 :=
    ite_eq_right fun ⟨a,_,k,hx,_⟩ => h ⟨(a,k),hx⟩
  have hy (y : n) (h : y ∉ Set.range c) (x : m) : shared r c x y = 0 :=
    ite_eq_right fun ⟨_,b,k,_,hy⟩ => h ⟨(b,k),hy⟩
  unfold energy
  rw [← Fintype.sum_of_injective r r.injective
    (fun p => ∑ y, (shared r c (r p) y)^2) _ (by intro i hi; simp [hx i hi]) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  have hcol (i : ι) : (∑ y, (shared r c (r (a,i)) y)^2) =
      ∑ p : β × ι, (shared r c (r (a,i)) (c p))^2 :=
    (Fintype.sum_of_injective c c.injective _ _ (by intro y h; simp [hy y h]) (fun _ => rfl)).symm
  simp_rw [hcol,Fintype.sum_prod_type,shared_entry,Matrix.one_apply]
  rw [sum_comm]
  simp

lemma good_block [Nonempty α] [Nonempty β] {ε : ℝ} (E : Matrix m n ℝ)
    (hE : energy E ≤ ε^2 * energy (shared r c)) :
    ∃ a b, energy (E.submatrix (atRow r a) (atRow c b)) ≤ ε^2 * Fintype.card ι := by
  rw [shared_energy] at hE
  simp_rw [mul_sum] at hE
  have hle : (∑ a, ∑ b, energy (E.submatrix (atRow r a) (atRow c b))) ≤ energy E := by
    have h := (subenergy E r.injective c.injective)
    unfold energy at *
    simp_rw [Fintype.sum_prod_type] at h
    refine le_trans (le_of_eq ?_) h
    exact sum_congr rfl fun _ _ => sum_comm
  by_contra! ht
  exact (not_lt_of_ge (hle.trans hE)) (sum_lt_sum_of_nonempty univ_nonempty
    fun a _ => sum_lt_sum_of_nonempty univ_nonempty fun b _ => ht a b)
end

/-! ## RankBound -/
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {α β m n : Type} [Fintype α] [Fintype β] [Fintype m] [Fintype n]
  [Nonempty α] [Nonempty β]
variable (r : α × ι ↪ m) (c : β × ι ↪ n)

/-- Frobenius norm, with no normalization. -/
def frob (A : Matrix m n ℝ) : ℝ := Real.sqrt (energy A)

lemma frob_sq (A : Matrix m n ℝ) : (frob A)^2 = energy A :=
  Real.sq_sqrt (by unfold energy; positivity)

/-- Arithmetic tensor geometry, Theorem 2.1, after flattening across a cut.
No rank, divisibility of minors, or a priori size bounds on G are assumed. -/
theorem robust_cut_rank {Z G E : Matrix m n ℝ} {b q : ℕ} {ε : ℝ}
    (hq : 1 ≤ q) (he : 0 ≤ ε) (he' : ε < 1)
    (h : shared r c = Z + G + E)
    (hz : Dyadic b Z) (hg : Multiple q G)
    (hE : frob E ≤ ε * frob (shared r c)) :
    ((shared r c).rank : ℝ) * (1-ε^2) *
      ((q:ℝ) - Real.logb 2 (1+ε / Real.sqrt (1-ε^2))) / (q+b : ℝ) ≤ (Z.rank : ℝ) := by
  classical
  have he2 := pow_le_pow_left₀ (show 0 ≤ frob E by unfold frob; positivity) hE 2
  rw [frob_sq, mul_pow, frob_sq] at he2
  obtain ⟨a,d,hsmall⟩ := good_block r c E he2
  let u := atRow r a
  let v := atRow c d
  have hid : Z.submatrix u v + G.submatrix u v + E.submatrix u v = 1 :=
    (congrArg (fun M : Matrix m n ℝ => M.submatrix u v) h.symm).trans (block_one r c a d)
  have hz' : Dyadic b (Z.submatrix u v) := fun i j => hz _ _
  have hg' : Multiple q (G.submatrix u v) := fun i j => hg _ _
  have hbound := (identity_bound hq he he' hz' hg' hid hsmall).trans
    (Nat.cast_le.mpr (Z.rank_submatrix_le u v))
  rw [shared_rank]
  simpa only [factor, mul_div_assoc, mul_assoc] using hbound
end

/-! ## Products -/
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open scoped Classical

/-- For a family of indices, P j lists the occurrences of index j on
one side of a cut. Values of a single shared index must coincide. -/
abbrev Slots {J : Type} (P X : J → Type) := (j : J) → P j → X j

def repeatLabels {J : Type} (P X : J → Type) [∀ j, Nonempty (P j)] :
    ((j : J) → X j) ↪ Slots P X where
  toFun a j _ := a j
  inj' := by
    intro a b h; funext j
    exact congrFun (congrFun h j) (Classical.arbitrary (P j))

section
variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (P U : A → Type) (Q V : B → Type) (L R X : J → Type)
variable [∀ a, Nonempty (P a)] [∀ b, Nonempty (Q b)]
  [∀ j, Nonempty (L j)] [∀ j, Nonempty (R j)]

/-- The product of Kronecker deltas, written directly in the input slots.
A labels occur only on the left, B only on the right and J on both. -/
def diagonalProduct : Matrix (Slots P U × Slots L X) (Slots Q V × Slots R X) ℝ :=
  Matrix.of fun x y =>
    (∏ a, if ∃ u : U a, ∀ t, x.1 a t = u then (1:ℝ) else 0) *
    (∏ b, if ∃ v : V b, ∀ t, y.1 b t = v then (1:ℝ) else 0) *
    (∏ j, if ∃ z : X j, (∀ t, x.2 j t = z) ∧ (∀ t, y.2 j t = z) then (1:ℝ) else 0)

def rowLabels := (repeatLabels P U).prodMap (repeatLabels L X)
def colLabels := (repeatLabels Q V).prodMap (repeatLabels R X)

lemma all_bits {T : Type} [Fintype T] (p : T → Prop) :
    (∏ t, if p t then (1:ℝ) else 0) = if ∀ t, p t then 1 else 0 := by
  split
  · rename_i h; simp [h]
  · rename_i h; push Not at h
    obtain ⟨t,ht⟩ := h
    exact prod_eq_zero (mem_univ t) (by simp [ht])

lemma bits_and (a b d : Prop) [Decidable a] [Decidable b] [Decidable d] :
    (if a then (1:ℝ) else 0) * (if b then 1 else 0) * (if d then 1 else 0) =
      if a ∧ b ∧ d then 1 else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hd : d <;> simp [ha,hb,hd]

variable [∀ a, Fintype (U a)] [∀ b, Fintype (V b)] [∀ j, Fintype (X j)]

theorem flatten :
    diagonalProduct P U Q V L R X =
      shared (rowLabels P U L X) (colLabels Q V R X) := by
  ext x y
  have iff' : (∃ a b k, rowLabels P U L X (a,k) = x ∧ colLabels Q V R X (b,k) = y) ↔
      ((∀ a, ∃ u, ∀ t, x.1 a t = u) ∧ (∀ b, ∃ v, ∀ t, y.1 b t = v) ∧
      ∀ j, ∃ z, (∀ t, x.2 j t = z) ∧ (∀ t, y.2 j t = z)) := by
    constructor
    · rintro ⟨a,b,k,rfl,rfl⟩
      exact ⟨fun i => ⟨a i, fun _ => rfl⟩, fun i => ⟨b i, fun _ => rfl⟩,
        fun j => ⟨k j, fun _ => rfl, fun _ => rfl⟩⟩
    · rintro ⟨ha,hb,hk⟩
      choose a ha using ha
      choose b hb using hb
      choose k hl hr using hk
      exact ⟨a,b,k,Prod.ext (funext fun i => funext fun t => (ha i t).symm)
        (funext fun j => funext fun t => (hl j t).symm),
        Prod.ext (funext fun i => funext fun t => (hb i t).symm)
        (funext fun j => funext fun t => (hr j t).symm)⟩
  simp only [diagonalProduct,shared,Matrix.of_apply,all_bits,iff']
  rw [bits_and]
  exact (congrArg (fun h : Decidable _ => @ite ℝ _ h 1 0) (Subsingleton.elim _ _))

variable [∀ a, Fintype (P a)] [∀ b, Fintype (Q b)] [∀ j, Fintype (L j)]
  [∀ j, Fintype (R j)] [∀ a, Nonempty (U a)] [∀ b, Nonempty (V b)]

omit [∀ a, Fintype (P a)] [∀ j, Fintype (L j)] in
theorem crossing_rank :
    (diagonalProduct P U Q V L R X).rank = ∏ j, Fintype.card (X j) := by
  rw [flatten, shared_rank, Fintype.card_pi]

theorem product_bound {Z G E : Matrix (Slots P U × Slots L X) (Slots Q V × Slots R X) ℝ}
    {b q : ℕ} {ε : ℝ} (hq : 1 ≤ q) (he : 0 ≤ ε) (he' : ε < 1)
    (h : diagonalProduct P U Q V L R X = Z + G + E)
    (hz : Dyadic b Z) (hg : Multiple q G)
    (hE : frob E ≤ ε * frob (diagonalProduct P U Q V L R X)) :
    ((∏ j, Fintype.card (X j) : ℕ) : ℝ) * (1-ε^2) *
      ((q:ℝ) - Real.logb 2 (1+ε / Real.sqrt (1-ε^2))) / (q+b : ℝ) ≤ (Z.rank : ℝ) := by
  rw [← crossing_rank P U Q V L R X]
  rw [flatten] at h hE ⊢
  exact robust_cut_rank _ _ hq he he' h hz hg hE
end
end

/-! ## TwoPoint -/
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The two-site logarithmic cost, at unit distance. -/
def alpha (ε : ℝ) := Real.logb 2 (1+3*ε)
def beta (b q : ℕ) := (b:ℝ)/(q+b : ℝ)
variable {b q : ℕ} {ε : ℝ}

lemma small_alpha (he : 0 ≤ ε) (h : alpha ε + beta b q < 1) :
    ε < 1/3 := by
  have hb : 0 ≤ beta b q := by unfold beta; positivity
  have h' : Real.logb 2 (1+3*ε) < Real.logb 2 2 := by
    rw [Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
    unfold alpha at h
    linarith
  have := (Real.logb_lt_logb_iff (by norm_num : (1:ℝ)<2) (by positivity) (by norm_num)).mp h'
  linarith

lemma factor_discount (he : 0 ≤ ε) (hq : 1 ≤ q) (h : alpha ε + beta b q < 1) :
    (1-(alpha ε + beta b q))/2 ≤ factor b q ε := by
  have hs := small_alpha he h
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) < q := by linarith
  have ht : 0 < (q:ℝ)+b := by positivity
  have hsqrt : 1/3 ≤ Real.sqrt (1-ε^2) := by
    rw [Real.le_sqrt (by norm_num) (by nlinarith)]
    nlinarith
  have ha : 0 ≤ alpha ε := Real.logb_nonneg (by norm_num) (by linarith)
  have hcost : Real.logb 2 (1+ε/Real.sqrt (1-ε^2)) ≤ alpha ε := by
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have h3 : 0 < Real.sqrt (1-ε^2) := by linarith
    apply add_le_add_right
    rw [div_le_iff₀ h3]
    nlinarith
  have ht1 : 1 ≤ (q:ℝ)+b := by linarith [(Nat.cast_nonneg (α := ℝ) b)]
  have hl : (1-(alpha ε + beta b q))*((q:ℝ)+b) ≤
      (q:ℝ)-Real.logb 2 (1+ε/Real.sqrt (1-ε^2)) := by
    unfold beta
    rw [sub_mul,add_mul,div_mul_cancel₀ _ ht.ne']
    nlinarith [mul_le_mul_of_nonneg_left ht1 ha]
  unfold factor
  rw [le_div_iff₀ ht]
  have h0 : 0 ≤ (1-(alpha ε + beta b q))*((q:ℝ)+b) :=
    mul_nonneg (by linarith) ht.le
  nlinarith [mul_le_mul_of_nonneg_right (by nlinarith : (1:ℝ)/2 ≤ 1-ε^2)
    (h0.trans hl)]

lemma log_bound {d r R x : ℝ} (hr : 0 < r) (hR : 1 ≤ R) (hD : R ≤ d)
    (hx : 0 < x) (hx' : x ≤ 1) (hb : r * (x/2) ≤ R) :
    x * (Real.logb 2 r - Real.logb 2 R) ≤ (1-x) * Real.logb 2 d + Real.logb 2 3 := by
  have hm := Real.geom_mean_le_arith_mean2_weighted hx.le (sub_nonneg.mpr hx')
    hr.le zero_le_one (show x+(1-x)=1 by ring)
  rw [Real.one_rpow, mul_one, mul_one] at hm
  have ht : r^x ≤ 3*R := by linarith
  have hR' : 0 < R := by linarith
  have hg := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) ht
  rw [Real.logb_rpow_eq_mul_logb_of_pos hr, Real.logb_mul (by norm_num) hR'.ne'] at hg
  have hrd := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hR' hD
  linarith [mul_le_mul_of_nonneg_left hrd (sub_nonneg.mpr hx')]
end

/-! ## Stability -/
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {α β m n : Type} [Fintype α] [Fintype β] [Fintype m] [Fintype n]
  [Nonempty α] [Nonempty β] [Nonempty ι]
variable (r : α × ι ↪ m) (c : β × ι ↪ n)

lemma shared_pos : 0 < frob (shared r c) := by
  unfold frob
  rw [shared_energy]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  positivity

/-- Theorem 1.1's stability inequality for the distance-scaled log rank.
At two sites the diameter and the half-perimeter both equal the distance. -/
theorem two_site_stability {Z G E : Matrix m n ℝ} {b q : ℕ} {d : ℝ}
    (hd : 0 ≤ d) (hq : 1 ≤ q) (h : shared r c = Z + G + E)
    (hz : Dyadic b Z) (hg : Multiple q G)
    (hsmall : alpha (frob E / frob (shared r c)) + beta b q < 1) :
    let loss := alpha (frob E / frob (shared r c)) + beta b q
    0 < Z.rank ∧
    (1-loss) * (d * Real.logb 2 ((shared r c).rank : ℝ) - d * Real.logb 2 (Z.rank : ℝ)) ≤
      loss * d * Real.logb 2 ((Fintype.card m:ℝ) * Fintype.card n) + d * Real.logb 2 3 := by
  let ε := frob E / frob (shared r c)
  let t := alpha ε + beta b q
  have ht : t < 1 := hsmall
  have hε : 0 ≤ ε := by unfold ε frob; positivity
  have ht0 : 0 ≤ t := add_nonneg
    (Real.logb_nonneg (by norm_num) (by linarith : 1 ≤ 1+3*ε)) (by unfold beta; positivity)
  have he : frob E ≤ ε * frob (shared r c) :=
    (div_mul_cancel₀ _ (shared_pos r c).ne').symm.le
  have hbound := robust_cut_rank r c hq hε (by linarith [small_alpha hε hsmall] : ε < 1) h hz hg he
  have h0 : 0 < ((shared r c).rank : ℝ) := by rw [shared_rank]; positivity
  have hlin : ((shared r c).rank : ℝ) * ((1-t)/2) ≤ Z.rank := by
    refine le_trans (mul_le_mul_of_nonneg_left (factor_discount hε hq hsmall) h0.le) ?_
    simpa only [factor, mul_div_assoc, mul_assoc] using hbound
  have hp : 0 < (Z.rank : ℝ) := lt_of_lt_of_le (mul_pos h0 (by linarith)) hlin
  have hp' : 0 < Z.rank := by exact_mod_cast hp
  have hR : (1:ℝ) ≤ Z.rank := by exact_mod_cast hp'
  have hm := hp'.trans_le Z.rank_le_card_height
  have hm' : (1:ℝ) ≤ Fintype.card m := by exact_mod_cast hm
  have hD : (Z.rank:ℝ) ≤ (Fintype.card m:ℝ) * Fintype.card n :=
    le_trans (Nat.cast_le.mpr Z.rank_le_card_width) (le_mul_of_one_le_left (by positivity) hm')
  have hb := log_bound h0 hR hD (by linarith : 0 < 1-t) (by linarith) hlin
  rw [sub_sub_cancel] at hb
  refine ⟨hp',?_⟩
  change (1-t)*_ ≤ t*d*_+_
  linarith only [mul_le_mul_of_nonneg_left hb hd]
end

/-! ## Spectral -/
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Multiplication on the two sides realizes a change of the two tensor legs. -/
def priced (φ : ∀ {m n : Type} [Fintype m] [Fintype n], Matrix m n ℂ → ℝ) : Prop :=
  (∀ {m n u v : Type} [Fintype m] [Fintype n] [Fintype u] [Fintype v]
      (A : Matrix m n ℂ) (L : Matrix u m ℂ) (R : Matrix n v ℂ), φ (L*A*R) ≤ φ A) ∧
  (∀ k : ℕ, φ (1 : Matrix (Fin k) (Fin k) ℂ) = k)

lemma through_rank (A : Matrix ι κ ℝ) :
    ∃ (L : Matrix ι (Fin A.rank) ℝ) (R : Matrix (Fin A.rank) κ ℝ),
      L * (1 : Matrix (Fin A.rank) (Fin A.rank) ℝ) * R = A := by
  let W := Submodule.span ℝ (Set.range A.col)
  let b := Module.finBasisOfFinrankEq ℝ W A.rank_eq_finrank_span_cols.symm
  let v (j : κ) : W := ⟨A.col j, Submodule.subset_span ⟨j,rfl⟩⟩
  let L : Matrix ι (Fin A.rank) ℝ := Matrix.of fun i k => (b k).val i
  let R : Matrix (Fin A.rank) κ ℝ := Matrix.of fun k j => b.repr (v j) k
  refine ⟨L,R,?_⟩
  rw [Matrix.mul_one]
  ext i j
  have eq := congrArg (fun x : W => (x : ι → ℝ) i) (b.sum_repr (v j))
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul] at eq
  simpa only [L, R, Matrix.of_apply, Matrix.mul_apply, mul_comm] using! eq

lemma rank_through (A : Matrix ι κ ℝ) :
    ∃ (L : Matrix (Fin A.rank) ι ℝ) (R : Matrix κ (Fin A.rank) ℝ),
      L * A * R = 1 := by
  classical
  obtain ⟨u,v,_,_,hd⟩ := fullMinor A
  let P : Matrix (Fin A.rank) ι ℝ := Matrix.of fun i k => if u i = k then 1 else 0
  let Q : Matrix κ (Fin A.rank) ℝ := Matrix.of fun k j => if k = v j then 1 else 0
  have hp : P*A = A.submatrix u id := by ext; simp [P, Matrix.mul_apply]
  have hm : P*A*Q = A.submatrix u v := by rw [hp]; ext; simp [Q, Matrix.mul_apply]
  refine ⟨(A.submatrix u v)⁻¹ * P, Q, ?_⟩
  rw [Matrix.mul_assoc _ P A, Matrix.mul_assoc _ (P*A), hm]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)

def liftC (A : Matrix ι κ ℝ) : Matrix ι κ ℂ := A.map Complex.ofReal

omit [Fintype ι] [Fintype κ] in
lemma lift_mul {T : Type} [Fintype T] (L : Matrix ι T ℝ) (R : Matrix T κ ℝ) :
    liftC (L*R) = liftC L * liftC R := by
  ext i j
  simp [liftC, Matrix.mul_apply]

omit [Fintype ι] in
@[simp] lemma lift_one [DecidableEq ι] : liftC (1 : Matrix ι ι ℝ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [liftC, Matrix.one_apply,h]

lemma price_eq_rank {φ : ∀ {m n : Type} [Fintype m] [Fintype n], Matrix m n ℂ → ℝ}
    (hp : priced @φ) (A : Matrix ι κ ℝ) : φ (liftC A) = A.rank := by
  obtain ⟨L,R,h⟩ := through_rank A
  obtain ⟨P,Q,h'⟩ := rank_through A
  have h1 := congrArg liftC h
  have h2 := congrArg liftC h'
  simp only [lift_mul,lift_one] at h1 h2
  apply le_antisymm
  · have ht := hp.1 (1 : Matrix (Fin A.rank) (Fin A.rank) ℂ) (liftC L) (liftC R)
    rw [h1,hp.2] at ht
    exact ht
  · have ht := hp.1 (liftC A) (liftC P) (liftC Q)
    rw [h2,hp.2] at ht
    exact ht

theorem rank_priced : priced (fun A => (A.rank:ℝ)) := by
  constructor
  · intro m n u v _ _ _ _ A L R
    exact Nat.cast_le.mpr ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
  · intro k; simp
end

/-! ## ComplexCut -/
section
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {b q : ℕ}
def normF (E : Matrix ι κ ℂ) : ℝ := Real.sqrt (∑ i, ∑ j, ‖E i j‖^2)

@[simp] lemma norm_lift (E : Matrix ι κ ℝ) : normF (liftC E) = frob E := by
  simp [normF, liftC, frob, energy, Complex.norm_real, Real.norm_eq_abs]

lemma rank_lift (A : Matrix ι κ ℝ) : (liftC A).rank = A.rank := by
  have h := price_eq_rank rank_priced A
  exact Nat.cast_injective (R := ℝ) h

omit [Fintype ι] [Fintype κ] in
/-- The integer grid hypotheses force even the complex error to be real. -/
lemma descend (Y : Matrix ι κ ℝ) (Z G E : Matrix ι κ ℂ)
    (h : liftC Y = Z + G + E)
    (hz : ∀ i j, ∃ k : ℤ, (2:ℂ)^b * Z i j = k)
    (hg : ∀ i j, ∃ k : ℤ, G i j = (2:ℂ)^q * k) :
    ∃ A B F : Matrix ι κ ℝ, Y = A + B + F ∧ Dyadic b A ∧ Multiple q B ∧
      Z = liftC A ∧ G = liftC B ∧ E = liftC F := by
  choose z hz' using hz
  choose g hg' using hg
  let A : Matrix ι κ ℝ := Matrix.of fun i j => (z i j:ℝ)/2^b
  let B : Matrix ι κ ℝ := Matrix.of fun i j => 2^q*(g i j:ℝ)
  have ha : Z = liftC A := by
    ext i j : 1
    simp only [liftC,A,Matrix.map_apply,Matrix.of_apply]
    push_cast
    exact (eq_div_iff (pow_ne_zero b (by norm_num : (2:ℂ) ≠ 0))).2 (by rw [mul_comm];exact hz' i j)
  have hb : G = liftC B := by
    ext i j : 1
    simp only [liftC,B,Matrix.map_apply,Matrix.of_apply]
    push_cast
    exact hg' i j
  refine ⟨A,B,Y-(A+B),by abel,?_,fun i j => ⟨g i j,rfl⟩,ha,hb,?_⟩
  · intro i j
    refine ⟨z i j,?_⟩
    simp only [A,Matrix.of_apply]
    field_simp
  · rw [ha,hb] at h
    have he : E = liftC Y - (liftC A + liftC B) := by rw [h]; abel
    rw [he]
    ext i j : 1
    simp [liftC]

variable {α β m n : Type} [Fintype α] [Fintype β] [Fintype m] [Fintype n]
    [Nonempty α] [Nonempty β] (r : α × ι ↪ m) (c : β × ι ↪ n)
    {Z G E : Matrix m n ℂ}

/-- The full rank bound with complex ambient scalars. -/
theorem complex_cut_rank {ε : ℝ} (hq : 1 ≤ q) (he : 0 ≤ ε) (he' : ε < 1)
    (h : liftC (shared r c) = Z + G + E)
    (hz : ∀ i j, ∃ k : ℤ, (2:ℂ)^b * Z i j = k)
    (hg : ∀ i j, ∃ k : ℤ, G i j = (2:ℂ)^q * k)
    (hE : normF E ≤ ε * normF (liftC (shared r c))) :
    ((liftC (shared r c)).rank : ℝ) * (1-ε^2) *
      ((q:ℝ) - Real.logb 2 (1+ε / Real.sqrt (1-ε^2))) / (q+b : ℝ) ≤ (Z.rank : ℝ) := by
  obtain ⟨A,B,F,h0,ha,hb,rfl,rfl,rfl⟩ := descend _ _ _ _ h hz hg
  rw [norm_lift,norm_lift] at hE
  rw [rank_lift,rank_lift]
  exact robust_cut_rank r c hq he he' h0 ha hb hE

/-- Two-site version of the second assertion of Theorem 1.1, uniform in
the choice of normalized restriction-monotone evaluation. -/
theorem spectral_stability [Nonempty ι]
    {φ : ∀ {u v : Type} [Fintype u] [Fintype v], Matrix u v ℂ → ℝ}
    (hp : priced @φ) {d : ℝ} (hd : 0 ≤ d) (hq : 1 ≤ q)
    (h : liftC (shared r c) = Z + G + E)
    (hz : ∀ i j, ∃ k : ℤ, (2:ℂ)^b * Z i j = k)
    (hg : ∀ i j, ∃ k : ℤ, G i j = (2:ℂ)^q * k)
    (hsmall : alpha (normF E / normF (liftC (shared r c))) + beta b q < 1) :
    let loss := alpha (normF E / normF (liftC (shared r c))) + beta b q
    0 < φ Z ∧
    (1-loss) * (d * Real.logb 2 (φ (liftC (shared r c))) - d * Real.logb 2 (φ Z)) ≤
      loss * d * Real.logb 2 ((Fintype.card m:ℝ) * Fintype.card n) + d * Real.logb 2 3 := by
  obtain ⟨A,B,F,h0,ha,hb,rfl,rfl,rfl⟩ := descend _ _ _ _ h hz hg
  simp only [norm_lift, price_eq_rank hp] at hsmall ⊢
  obtain ⟨hpos, hest⟩ := two_site_stability r c hd hq h0 ha hb hsmall
  exact ⟨by exact_mod_cast hpos, hest⟩
end

section
open scoped Classical
variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
variable (P U : A → Type) (Q V : B → Type) (L R X : J → Type)
variable [∀ a, Nonempty (P a)] [∀ b, Nonempty (Q b)]
  [∀ j, Nonempty (L j)] [∀ j, Nonempty (R j)]

variable [∀ a, Fintype (U a)] [∀ b, Fintype (V b)] [∀ j, Fintype (X j)]
variable [∀ a, Fintype (P a)] [∀ b, Fintype (Q b)] [∀ j, Fintype (L j)]
  [∀ j, Fintype (R j)] [∀ a, Nonempty (U a)] [∀ b, Nonempty (V b)]

/-- Theorem 2.1 for the product of local and crossing Kronecker deltas.
This statement uses the rank of Y itself, not an a priori value for that rank. -/
theorem theorem_2_1 {Z G E : Matrix (Slots P U × Slots L X) (Slots Q V × Slots R X) ℂ}
    {b q : ℕ} {ε : ℝ} (hq : 1 ≤ q) (he : 0 ≤ ε) (he' : ε < 1)
    (h : liftC (diagonalProduct P U Q V L R X) = Z + G + E)
    (hz : ∀ i j, ∃ k : ℤ, (2:ℂ)^b * Z i j = k)
    (hg : ∀ i j, ∃ k : ℤ, G i j = (2:ℂ)^q * k)
    (hE : normF E ≤ ε * normF (liftC (diagonalProduct P U Q V L R X))) :
    ((liftC (diagonalProduct P U Q V L R X)).rank : ℝ) * (1-ε^2) *
      ((q:ℝ) - Real.logb 2 (1+ε / Real.sqrt (1-ε^2))) / (q+b : ℝ) ≤ (Z.rank : ℝ) := by
  rw [flatten] at h hE ⊢
  exact complex_cut_rank _ _ hq he he' h hz hg hE
end
/-! ## Remaining error and the two-site supremum -/
section
variable {ι α β m n : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype m] [Fintype n]
variable (r : α × ι ↪ m) (c : β × ι ↪ n) {Z G E : Matrix m n ℂ} {b q : ℕ}

omit [Fintype m] [Fintype n] in
/-- The residual error is dyadic on the very same grid. No norm bound is needed. -/
theorem residual_grid (h : liftC (shared r c) = Z + G + E)
    (hz : ∀ i j, ∃ k : ℤ, (2:ℂ)^b * Z i j = k)
    (hg : ∀ i j, ∃ k : ℤ, G i j = (2:ℂ)^q * k) :
    ∀ i j, ∃ k : ℤ, (2:ℂ)^b * E i j = k := by
  classical
  intro i j
  obtain ⟨z, hz'⟩ := hz i j
  obtain ⟨g, hg'⟩ := hg i j
  have bit : ∃ y : ℤ, liftC (shared r c) i j = y := by
    simp only [liftC, Matrix.map_apply, shared, Matrix.of_apply]
    split
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  obtain ⟨y, hy⟩ := bit
  rw [h, Matrix.add_apply, Matrix.add_apply, hg'] at hy
  refine ⟨2^b * y - z - 2^b * (2^q * g), ?_⟩
  push_cast
  rw [← hy, ← hz']
  ring

/-- A normalized, restriction-monotone evaluation on matrices. -/
structure Evaluation where
  eval : ∀ {u v : Type} [Fintype u] [Fintype v], Matrix u v ℂ → ℝ
  valid : priced @eval

/-- A concrete witness for the matrix class. -/
def rankEvaluation : Evaluation := ⟨fun A => (A.rank : ℝ), rank_priced⟩

variable {I : Type*} [Nonempty I] (family : I → Evaluation)

/-- Pointwise supremum on the two sites, separated by distance d. -/
def cost (d : ℝ) (A : Matrix m n ℂ) : ℝ :=
  ⨆ i, d * Real.logb 2 ((family i).eval A)

theorem cost_eq (d : ℝ) (A : Matrix m n ℝ) :
    cost family d (liftC A) = d * Real.logb 2 A.rank := by
  unfold cost
  simp_rw [fun i => price_eq_rank (family i).valid A]
  exact ciSup_const

/-- The two-site estimate for the pointwise supremum of any nonempty
family. In particular, one may take all matrix evaluations. No existence
claim about compatible extensions to larger point sets is used. -/
theorem supremum_stability [Nonempty α] [Nonempty β] [Nonempty ι]
    {d : ℝ} (hd : 0 ≤ d) (hq : 1 ≤ q)
    (h : liftC (shared r c) = Z + G + E)
    (hz : ∀ i j, ∃ k : ℤ, (2:ℂ)^b * Z i j = k)
    (hg : ∀ i j, ∃ k : ℤ, G i j = (2:ℂ)^q * k)
    (hsmall : alpha (normF E / normF (liftC (shared r c))) + beta b q < 1) :
    let loss := alpha (normF E / normF (liftC (shared r c))) + beta b q
    0 < Z.rank ∧
    (1-loss) * (cost family d (liftC (shared r c)) - cost family d Z) ≤
      loss * d * Real.logb 2 ((Fintype.card m:ℝ) * Fintype.card n) + d * Real.logb 2 3 := by
  obtain ⟨A,B,F,h0,ha,hb,rfl,rfl,rfl⟩ := descend _ _ _ _ h hz hg
  simp only [norm_lift, cost_eq, rank_lift] at hsmall ⊢
  exact two_site_stability r c hd hq h0 ha hb hsmall
end
end TwoErrors
