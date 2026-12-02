import OMAStatements.S_mo_219106
import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

-- Credit: @Alexa-Lin

open Matrix OMA.S_mo_219106
open scoped Kronecker

private theorem had256 : ∃ H : Matrix (Fin 256) (Fin 256) ℝ, H.IsHadamard := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
  have h : A.IsHadamard := by
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [A, Unitary.mem_iff]
    all_goals ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have h4 := h.kronecker h
  have h16 := h4.kronecker h4
  have h256 := h16.kronecker h16
  let e := Fintype.equivFin ((Fin 2 × Fin 2) × (Fin 2 × Fin 2))
  let f := (e.prodCongr e).trans finProdFinEquiv
  exact ⟨_, h256.reindex f f⟩

private theorem cross_bound {n : Type} [Fintype n] (U : Matrix n n ℝ)
    (h : ∀ i j, |U i j| ≤ 1/16) (a b : n → ℤ) :
    |(fun i => (a i : ℝ)) ⬝ᵥ (U *ᵥ (fun j => (b j : ℝ)))| ≤
    (∑ i, (a i : ℝ)^2) * (∑ j, (b j : ℝ)^2) / 16 := by
  have hz (k : ℤ) : |(k : ℝ)| ≤ (k : ℝ)^2 := by
    exact_mod_cast (show |k| ≤ k^2 by rw [← sq_abs]; nlinarith [Int.le_self_sq |k|])
  rw [dot_mulVec_eq_sum_sum]
  calc
    _ ≤ ∑ j, |∑ i, (a i : ℝ) * U i j * (b j : ℝ)| := Finset.abs_sum_le_sum_abs .. 
    _ ≤ ∑ j, ∑ i, ((a i : ℝ)^2 * (1/16) * (b j : ℝ)^2) := by
      gcongr with j
      apply (Finset.abs_sum_le_sum_abs ..).trans
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, abs_mul]
      gcongr
      · exact hz _
      · exact h _ _
      · exact hz _
    _ = _ := by simp_rw [← Finset.sum_mul]; rw [← Finset.mul_sum]; ring

private theorem adj {n : Type} [Fintype n] (U : Matrix n n ℝ) (a b : n → ℝ) :
    a ⬝ᵥ (U *ᵥ b) = (Uᵀ *ᵥ a) ⬝ᵥ b := by rw [dotProduct_mulVec, mulVec_transpose]

private theorem iso {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℝ)
    (h : Uᵀ * U = 1) (a : n → ℝ) : (U *ᵥ a) ⬝ᵥ (U *ᵥ a) = a ⬝ᵥ a := by
  rw [adj, mulVec_mulVec, h, one_mulVec]

private theorem energies {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (h : Uᵀ * U = 1) (g : U * Uᵀ = 1) (a b : Fin n → ℝ) :
    let l := (5/4 : ℝ) • a + (3/4 : ℝ) • (U *ᵥ b)
    let r := (3/4 : ℝ) • (Uᵀ *ᵥ a) + (5/4 : ℝ) • b
    l ⬝ᵥ l = 25/16 * (a ⬝ᵥ a) + 9/16 * (b ⬝ᵥ b) + 15/8 * (a ⬝ᵥ (U *ᵥ b)) ∧
    r ⬝ᵥ r = 9/16 * (a ⬝ᵥ a) + 25/16 * (b ⬝ᵥ b) + 15/8 * (a ⬝ᵥ (U *ᵥ b)) := by
  have g' : Uᵀᵀ * Uᵀ = 1 := by simpa using g
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    iso U h, iso Uᵀ g', dotProduct_comm (U *ᵥ b) a, dotProduct_comm b (Uᵀ *ᵥ a), ← adj]
  constructor <;> ring

private theorem boosted_det {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (h : Uᵀ * U = 1) :
    (fromBlocks ((5/4 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) ((3/4 : ℝ) • U)
      ((3/4 : ℝ) • Uᵀ) ((5/4 : ℝ) • 1)).det = 1 := by
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  have small : I - ((3/5 : ℝ) • Uᵀ) * ((3/5 : ℝ) • U) = (16/25 : ℝ) • I := by
    rw [smul_mul_assoc, mul_smul_comm, h, smul_smul]
    change I - _ • I = _
    module
  have scaled : (5/4 : ℝ) • fromBlocks I ((3/5 : ℝ) • U) ((3/5 : ℝ) • Uᵀ) I =
      fromBlocks ((5/4 : ℝ) • I) ((3/4 : ℝ) • U) ((3/4 : ℝ) • Uᵀ) ((5/4 : ℝ) • I) := by
    rw [fromBlocks_smul]; norm_num [smul_smul]
  rw [← scaled, det_smul, det_fromBlocks_one₁₁, small, det_smul]
  simp only [I, det_one, mul_one, Fintype.card_sum, Fintype.card_fin, pow_add]
  rw [← mul_pow, ← mul_pow]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_219106.main := by
  obtain ⟨H, hH⟩ := had256
  let U := (1/16 : ℝ) • H
  have ortho : Uᵀ * U = 1 := by
    have h := hH.conjTranspose_mul
    simp only [conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] at h
    simp [U, transpose_smul, smul_mul_assoc, mul_smul_comm, h, smul_smul]
    <;> norm_num
  have ortho' : U * Uᵀ = 1 := mul_eq_one_comm.mp ortho
  let M := fromBlocks ((5/4 : ℝ) • (1 : Matrix (Fin 256) (Fin 256) ℝ))
      ((3/4 : ℝ) • U) ((3/4 : ℝ) • Uᵀ) ((5/4 : ℝ) • (1 : Matrix (Fin 256) (Fin 256) ℝ))
  have forms (x : Fin 256 ⊕ Fin 256 → ℝ) :
      let a := x ∘ Sum.inl
      let b := x ∘ Sum.inr
      splitForm (M *ᵥ x) = splitForm x ∧
      ∑ i, (M *ᵥ x) i ^ 2 =
        17/8 * (a ⬝ᵥ a + b ⬝ᵥ b) + 15/4 * (a ⬝ᵥ (U *ᵥ b)) := by
    dsimp only
    obtain ⟨hl, hr⟩ := energies U ortho ortho' (x ∘ Sum.inl) (x ∘ Sum.inr)
    simp only [M, splitForm, fromBlocks_mulVec, smul_mulVec, one_mulVec,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sq]
    change (_ ⬝ᵥ _ - _ ⬝ᵥ _ = _ ⬝ᵥ _ - _ ⬝ᵥ _) ∧ (_ ⬝ᵥ _ + _ ⬝ᵥ _ = _)
    rw [hl, hr]
    simp only [Function.comp_def]
    constructor <;> ring
  refine ⟨256, M, by decide, boosted_det U ortho, fun x => (forms x).1, ?_⟩
  intro z hn hz
  let x := fun i => (z i : ℝ)
  let a := x ∘ Sum.inl
  let b := x ∘ Sum.inr
  have he : a ⬝ᵥ a = b ⬝ᵥ b := sub_eq_zero.mp (by simpa [a,b,x,splitForm,dotProduct,sq,Function.comp_def] using hz)
  have hs : 1 ≤ a ⬝ᵥ a := by
    by_contra! hh
    have hi : (∑ i : Fin 256, z (.inl i)^2) < 1 := by
      exact_mod_cast (show (∑ i : Fin 256, (z (.inl i) : ℝ)^2) < 1 by simpa [a,x,dotProduct,sq,Function.comp_def] using hh)
    have hj : (∑ i : Fin 256, z (.inr i)^2) < 1 := by
      rw [he] at hh
      exact_mod_cast (show (∑ i : Fin 256, (z (.inr i) : ℝ)^2) < 1 by simpa [b,x,dotProduct,sq,Function.comp_def] using hh)
    apply hn
    funext i
    cases i with
    | inl i =>
      have := Finset.single_le_sum (f := fun j => z (Sum.inl j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      change z (.inl i) = 0
      nlinarith
    | inr i =>
      have := Finset.single_le_sum (f := fun j => z (Sum.inr j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      change z (.inr i) = 0
      nlinarith
  change 4 < ∑ i, (M *ᵥ x) i ^ 2
  rw [(forms x).2]
  change 4 < 17/8 * (a ⬝ᵥ a + b ⬝ᵥ b) + 15/4 * (a ⬝ᵥ (U *ᵥ b))
  by_cases hl : 8 < a ⬝ᵥ a
  · have hn2 : 0 ≤ (a + U *ᵥ b) ⬝ᵥ (a + U *ᵥ b) :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    simp only [add_dotProduct, dotProduct_add, iso U ortho, dotProduct_comm (U *ᵥ b) a] at hn2
    linarith
  · have hb (i j) : |U i j| ≤ 1/16 := by
      have hk := (Unitary.mem_iff.mp (hH.apply_mem i j)).1
      simp only [star_trivial] at hk
      have hab : |H i j| = 1 := by
        rw [abs_eq_max_neg]; rcases mul_self_eq_one_iff.mp hk with h|h <;> rw [h] <;> norm_num
      simp [U, abs_mul, hab]
      <;> norm_num
    have hc := cross_bound U hb (z ∘ Sum.inl) (z ∘ Sum.inr)
    have hc' : |a ⬝ᵥ (U *ᵥ b)| ≤ (a ⬝ᵥ a) * (b ⬝ᵥ b) / 16 := by
      simpa [a,b,x,Function.comp_def,dotProduct,sq] using hc
    have := (abs_le.mp hc').1
    rw [← he] at *
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 8 - a ⬝ᵥ a by linarith)]
