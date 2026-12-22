module

public import PaperLib.Analysis.OperatorAlgebraClassification.Kirchberg.HomotopyUniqueness

/-!
# Continuous Homotopy Intertwining and Kirchberg--Phillips Homotopy Classification

This module completes the pure-proof under standard Lean axioms of the Kirchberg--Phillips
UCT-free homotopy
classification theorem (`kirchberg_phillips_homotopy_classification_proof`):
1. `concat3Homotopy`: 3-segment whiskering concatenation of pointwise continuous homotopies.
2. `homotopy_intertwine_halfStep`: single alternating whiskering step on `A` using
   `HasBasicHomotopyPath A A`, shrinking `osc(H', F_next) < 2 ε` while keeping
   `osc(K', G) < 3 δK + 2 ε` completely independent of `osc(H)`.
3. `exists_starAlgEquiv_homotopic_of_hasBasicHomotopyPath`: full continuous homotopy intertwining
   for separable unital `C*`-algebras satisfying `HasBasicHomotopyPath A A` and
   `HasBasicHomotopyPath B B`, producing `Φ : A ≃⋆ₐ[ℂ] B` with `StrongAsympUnitaryEquiv f Φ`
   (and hence `HomotopicStarAlgHom Φ.toStarAlgHom f`).
4. `kirchberg_phillips_homotopy_classification_proof`: instantiation to unital Kirchberg algebras
   via `hasBasicHomotopyPath_of_isKirchbergAlgebra`.
-/

@[expose] public section
noncomputable section

open Filter Topology TopologicalSpace
open scoped CStarAlgebra unitInterval

namespace CStarAlgebra.Kirchberg

section HomotopyConcat

variable {X Y : Type*} [CStarAlgebra X] [CStarAlgebra Y]

lemma starAlgHom_norm_sub_le (φ : X →⋆ₐ[ℂ] Y) (x₁ x₂ : X) : ‖φ x₁ - φ x₂‖ ≤ ‖x₁ - x₂‖ := by
  rw [← map_sub]
  exact NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom (x₁ - x₂)

lemma continuous_starAlgHom (φ : X →⋆ₐ[ℂ] Y) : Continuous φ := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  exact (starAlgHom_norm_sub_le φ y x).trans_lt hy

/-- Three-segment concatenation of pointwise continuous homotopies `H₁, H₂, H₃ : I → (X →⋆ₐ[ℂ] Y)`
on `[0, 1/3]`, `[1/3, 2/3]`, and `[2/3, 1]`. -/
def concat3Homotopy (H₁ H₂ H₃ : I → (X →⋆ₐ[ℂ] Y)) (r : I) : X →⋆ₐ[ℂ] Y :=
  if (r : ℝ) ≤ 1 / 3 then H₁ (clampUnit (3 * (r : ℝ)))
  else if (r : ℝ) ≤ 2 / 3 then H₂ (clampUnit (3 * (r : ℝ) - 1))
  else H₃ (clampUnit (3 * (r : ℝ) - 2))

@[simp] lemma concat3Homotopy_zero (H₁ H₂ H₃ : I → (X →⋆ₐ[ℂ] Y)) :
    concat3Homotopy H₁ H₂ H₃ 0 = H₁ 0 := by
  have h0 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  simp only [concat3Homotopy, Set.Icc.coe_zero, h0, ↓reduceIte, mul_zero]
  rw [clampUnit_of_le_zero le_rfl]

@[simp] lemma concat3Homotopy_one (H₁ H₂ H₃ : I → (X →⋆ₐ[ℂ] Y)) :
    concat3Homotopy H₁ H₂ H₃ 1 = H₃ 1 := by
  have h1 : ¬ ((1 : ℝ) ≤ 1 / 3) := by norm_num
  have h2 : ¬ ((1 : ℝ) ≤ 2 / 3) := by norm_num
  simp only [concat3Homotopy, Set.Icc.coe_one, h1, h2, ↓reduceIte]
  rw [clampUnit_of_one_le (by norm_num)]

lemma continuous_concat3Homotopy {H₁ H₂ H₃ : I → (X →⋆ₐ[ℂ] Y)}
    (h1c : ∀ x, Continuous fun r : I ↦ H₁ r x)
    (h2c : ∀ x, Continuous fun r : I ↦ H₂ r x)
    (h3c : ∀ x, Continuous fun r : I ↦ H₃ r x)
    (h12 : H₁ 1 = H₂ 0) (h23 : H₂ 1 = H₃ 0) (x : X) :
    Continuous fun r : I ↦ concat3Homotopy H₁ H₂ H₃ r x := by
  have hc1 : Continuous fun r : I ↦ H₁ (clampUnit (3 * (r : ℝ))) x :=
    (h1c x).comp (continuous_clampUnit.comp (continuous_const.mul continuous_subtypeVal))
  have hc2 : Continuous fun r : I ↦ H₂ (clampUnit (3 * (r : ℝ) - 1)) x :=
    (h2c x).comp (continuous_clampUnit.comp
      ((continuous_const.mul continuous_subtypeVal).sub continuous_const))
  have hc3 : Continuous fun r : I ↦ H₃ (clampUnit (3 * (r : ℝ) - 2)) x :=
    (h3c x).comp (continuous_clampUnit.comp
      ((continuous_const.mul continuous_subtypeVal).sub continuous_const))
  have hc23 : Continuous fun r : I ↦
      if (r : ℝ) ≤ 2 / 3 then H₂ (clampUnit (3 * (r : ℝ) - 1)) x
      else H₃ (clampUnit (3 * (r : ℝ) - 2)) x := by
    refine Continuous.if_le hc2 hc3 continuous_subtypeVal continuous_const fun r hr ↦ ?_
    rw [hr, clampUnit_of_one_le (by norm_num), clampUnit_of_le_zero (by norm_num), h23]
  have hc123 : Continuous fun r : I ↦
      if (r : ℝ) ≤ 1 / 3 then H₁ (clampUnit (3 * (r : ℝ))) x
      else if (r : ℝ) ≤ 2 / 3 then H₂ (clampUnit (3 * (r : ℝ) - 1)) x
      else H₃ (clampUnit (3 * (r : ℝ) - 2)) x := by
    refine Continuous.if_le hc1 hc23 continuous_subtypeVal continuous_const fun r hr ↦ ?_
    have hle : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
    simp only [hr, hle, ↓reduceIte]
    rw [clampUnit_of_one_le (by norm_num), clampUnit_of_le_zero (by norm_num), h12]
  refine hc123.congr fun r ↦ ?_
  dsimp only [concat3Homotopy]
  split_ifs <;> rfl

/-- Pointwise limit of a sequence of unital `*`-homomorphisms is a unital `*`-homomorphism. -/
def starAlgHomOfPointwiseLimit (φ : ℕ → (X →⋆ₐ[ℂ] Y))
    (hlim : ∀ x : X, ∃ y : Y, Tendsto (fun n ↦ φ n x) atTop (𝓝 y)) :
    { Φ : X →⋆ₐ[ℂ] Y // ∀ x : X, Tendsto (fun n ↦ φ n x) atTop (𝓝 (Φ x)) } := by
  let f : X → Y := fun x ↦ Classical.choose (hlim x)
  have hf : ∀ x : X, Tendsto (fun n ↦ φ n x) atTop (𝓝 (f x)) :=
    fun x ↦ Classical.choose_spec (hlim x)
  refine ⟨{
    toFun := f
    map_one' := tendsto_nhds_unique (hf 1) (by simp)
    map_mul' := fun x y ↦
      tendsto_nhds_unique (hf (x * y)) (by simpa [map_mul] using (hf x).mul (hf y))
    map_zero' := tendsto_nhds_unique (hf 0) (by simp)
    map_add' := fun x y ↦
      tendsto_nhds_unique (hf (x + y)) (by simpa [map_add] using (hf x).add (hf y))
    commutes' := fun c ↦
      tendsto_nhds_unique (hf (algebraMap ℂ X c))
        (by simp only [AlgHomClass.commutes]; exact tendsto_const_nhds)
    map_star' := fun x ↦
      tendsto_nhds_unique (hf (star x))
        (by simp only [map_star]; exact (continuous_star.tendsto (f x)).comp (hf x)) }, hf⟩

end HomotopyConcat

section WhiskeringHalfStep

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- **3-Segment Whiskering Half-Step**:
given a homotopy equivalence datum `(φ, ψ, H, K)` with `osc(K, G) < δK`, any `F_next ⊇ ψ(G)`, and
any `ε > 0`, `HasBasicHomotopyPath A A` produces a continuous unitary path `w : I → unitary A`
starting at `1` and updated `(ψ', H', K')` with `ψ' = Ad(w 1) ∘ ψ` such that:
- `osc(H', F_next) < 2 * ε`,
- `osc(K', G) < 3 * δK + 2 * ε` (completely independent of `osc(H)`!),
- `‖ψ' b - ψ b‖ < δK + ε` for every `b ∈ G`,
- for any `a ∈ F_next` with `osc(H, {a}) < δH`, `‖Ad(w r)(a) - a‖ < 2 * δH + ε` for all `r : I`. -/
theorem homotopy_intertwine_halfStep
    (hbasic : HasBasicHomotopyPath A A)
    (φ : A →⋆ₐ[ℂ] B) (ψ : B →⋆ₐ[ℂ] A)
    (H : I → (A →⋆ₐ[ℂ] A)) (hH_cont : ∀ a, Continuous fun r ↦ H r a)
    (hH0 : H 0 = ψ.comp φ) (hH1 : H 1 = StarAlgHom.id ℂ A)
    (K : I → (B →⋆ₐ[ℂ] B)) (hK_cont : ∀ b, Continuous fun r ↦ K r b)
    (hK0 : K 0 = φ.comp ψ) (hK1 : K 1 = StarAlgHom.id ℂ B)
    (G : Finset B) {δK : ℝ} (hδK : 0 < δK)
    (hK_osc : ∀ r : I, ∀ b ∈ G, ‖K r b - b‖ < δK)
    (F_next : Finset A) (hG_sub : ∀ b ∈ G, ψ b ∈ F_next)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (w : I → unitary A) (H' : I → (A →⋆ₐ[ℂ] A)) (K' : I → (B →⋆ₐ[ℂ] B)),
      let ψ' : B →⋆ₐ[ℂ] A := conjStarAlgHom (w 1) ψ
      Continuous w ∧ w 0 = 1 ∧
      (∀ a, Continuous fun r ↦ H' r a) ∧ H' 0 = ψ'.comp φ ∧ H' 1 = StarAlgHom.id ℂ A ∧
      (∀ b, Continuous fun r ↦ K' r b) ∧ K' 0 = φ.comp ψ' ∧ K' 1 = StarAlgHom.id ℂ B ∧
      (∀ r : I, ∀ a ∈ F_next, ‖H' r a - a‖ < 2 * ε) ∧
      (∀ r : I, ∀ b ∈ G, ‖K' r b - b‖ < 3 * δK + 2 * ε) ∧
      (∀ b ∈ G, ‖ψ' b - ψ b‖ < δK + ε) ∧
      (∀ a ∈ F_next, ∀ {δH : ℝ}, (∀ r : I, ‖H r a - a‖ < δH) →
        ∀ r : I, ‖(w r : A) * a * star (w r : A) - a‖ < 2 * δH + ε) := by
  obtain ⟨w, hw_cont, hw0, hw_est⟩ := hbasic H hH_cont F_next hε
  let ψ' : B →⋆ₐ[ℂ] A := conjStarAlgHom (w 1) ψ
  let H' : I → (A →⋆ₐ[ℂ] A) := fun r ↦ conjStarAlgHom (w 1 * star (w r)) (H r)
  have hH'_cont : ∀ a, Continuous fun r ↦ H' r a := fun a ↦ by
    have hv : Continuous fun r : I ↦ ((w 1 * star (w r) : unitary A) : A) :=
      continuous_subtypeVal.comp (continuous_const.mul (continuous_star.comp hw_cont))
    exact (hv.mul (hH_cont a)).mul (continuous_star.comp hv)
  have hH'0 : H' 0 = ψ'.comp φ := by
    ext a
    change ((w 1 * star (w 0) : unitary A) : A) * H 0 a *
      star ((w 1 * star (w 0) : unitary A) : A) = (w 1 : A) * ψ (φ a) * star (w 1 : A)
    rw [hw0, star_one, mul_one, hH0]; rfl
  have hH'1 : H' 1 = StarAlgHom.id ℂ A := by
    ext a
    change ((w 1 * star (w 1) : unitary A) : A) * H 1 a *
      star ((w 1 * star (w 1) : unitary A) : A) = a
    have h1 : w 1 * star (w 1) = 1 := Subtype.ext (w 1).property.2
    rw [h1, hH1]; simp
  have hH'0_est : ∀ a ∈ F_next, ‖H' 0 a - a‖ < ε := fun a ha ↦ by
    have h1 := hw_est 1 a ha
    rw [hH1] at h1
    have heq : H' 0 a = (w 1 : A) * H 0 a * star (w 1 : A) := by
      rw [hH'0, hH0]; rfl
    simpa [heq] using h1
  have hH'_osc : ∀ r : I, ∀ a ∈ F_next, ‖H' r a - a‖ < 2 * ε := fun r a ha ↦ by
    have hdiff : ‖H' r a - H' 0 a‖ < ε := by
      have heq : H' r a - H' 0 a =
          ((w 1 * star (w r) : unitary A) : A) *
            (H r a - (w r : A) * H 0 a * star (w r : A)) *
            star ((w 1 * star (w r) : unitary A) : A) := by
        have hwr : star (w r : A) * (w r : A) = 1 := (w r).property.1
        have hH'0a : H' 0 a = (w 1 : A) * H 0 a * star (w 1 : A) := by rw [hH'0, hH0]; rfl
        rw [hH'0a]
        change ((w 1 * star (w r) : unitary A) : A) * H r a *
            star ((w 1 * star (w r) : unitary A) : A) -
            (w 1 : A) * H 0 a * star (w 1 : A) = _
        simp only [Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star]
        calc (w 1 : A) * star (w r : A) * H r a * ((w r : A) * star (w 1 : A)) -
              (w 1 : A) * H 0 a * star (w 1 : A)
            = (w 1 : A) * star (w r : A) * H r a * (w r : A) * star (w 1 : A) -
              (w 1 : A) * (star (w r : A) * (w r : A)) * H 0 a *
                (star (w r : A) * (w r : A)) * star (w 1 : A) := by rw [hwr]; noncomm_ring
          _ = _ := by noncomm_ring
      rw [heq, norm_unitaryConj, norm_sub_rev]
      exact hw_est r a ha
    have h0 := hH'0_est a ha
    have htri : ‖H' r a - a‖ ≤ ‖H' r a - H' 0 a‖ + ‖H' 0 a - a‖ := by
      simpa using norm_add_le (H' r a - H' 0 a) (H' 0 a - a)
    linarith
  have hψ'_move : ∀ b ∈ G, ‖ψ' b - ψ b‖ < δK + ε := fun b hb ↦ by
    have h1 : ‖ψ' b - ψ' (φ (ψ b))‖ ≤ ‖b - φ (ψ b)‖ := starAlgHom_norm_sub_le ψ' b (φ (ψ b))
    have h1' : ‖b - φ (ψ b)‖ < δK := by
      rw [norm_sub_rev]; simpa [hK0] using hK_osc 0 b hb
    have h2 : ‖ψ' (φ (ψ b)) - ψ b‖ < ε := by
      simpa [hH'0] using hH'0_est (ψ b) (hG_sub b hb)
    have htri : ‖ψ' b - ψ b‖ ≤ ‖ψ' b - ψ' (φ (ψ b))‖ + ‖ψ' (φ (ψ b)) - ψ b‖ := by
      simpa using norm_add_le (ψ' b - ψ' (φ (ψ b))) (ψ' (φ (ψ b)) - ψ b)
    linarith
  -- 3-segment whiskering homotopy `K'`
  let K₁ : I → (B →⋆ₐ[ℂ] B) := fun s ↦ (φ.comp ψ').comp (K (unitInterval.symm s))
  let K₂ : I → (B →⋆ₐ[ℂ] B) := fun s ↦ φ.comp ((H' s).comp ψ)
  let K' : I → (B →⋆ₐ[ℂ] B) := concat3Homotopy K₁ K₂ K
  have hK₁_cont : ∀ b, Continuous fun s : I ↦ K₁ s b := fun b ↦
    (continuous_starAlgHom (φ.comp ψ')).comp ((hK_cont b).comp unitInterval.continuous_symm)
  have hK₂_cont : ∀ b, Continuous fun s : I ↦ K₂ s b := fun b ↦
    (continuous_starAlgHom φ).comp (hH'_cont (ψ b))
  have hK₁₂ : K₁ 1 = K₂ 0 := by
    ext b; simp [K₁, K₂, hK0, hH'0]
  have hK₂₃ : K₂ 1 = K 0 := by
    ext b; simp [K₂, hH'1, hK0]
  have hK'_cont : ∀ b, Continuous fun r : I ↦ K' r b :=
    continuous_concat3Homotopy hK₁_cont hK₂_cont hK_cont hK₁₂ hK₂₃
  have hK'0 : K' 0 = φ.comp ψ' := by
    dsimp only [K']; rw [concat3Homotopy_zero]; ext b; simp [K₁, hK1]
  have hK'1 : K' 1 = StarAlgHom.id ℂ B := by
    dsimp only [K']; rw [concat3Homotopy_one]; exact hK1
  have hK'_osc : ∀ r : I, ∀ b ∈ G, ‖K' r b - b‖ < 3 * δK + 2 * ε := fun r b hb ↦ by
    dsimp only [K', concat3Homotopy]
    split_ifs
    · -- Segment 1: `φ (ψ' (K (symm s) b))`
      let s : I := unitInterval.symm (clampUnit (3 * (r : ℝ)))
      change ‖φ (ψ' (K s b)) - b‖ < 3 * δK + 2 * ε
      have h1 : ‖φ (ψ' (K s b)) - φ (ψ' b)‖ ≤ ‖K s b - b‖ :=
        starAlgHom_norm_sub_le (φ.comp ψ') (K s b) b
      have h1' : ‖K s b - b‖ < δK := hK_osc s b hb
      have h2 : ‖φ (ψ' b) - φ (ψ b)‖ ≤ ‖ψ' b - ψ b‖ := starAlgHom_norm_sub_le φ (ψ' b) (ψ b)
      have h2' : ‖ψ' b - ψ b‖ < δK + ε := hψ'_move b hb
      have h3 : ‖φ (ψ b) - b‖ < δK := by simpa [hK0] using hK_osc 0 b hb
      have htri : ‖φ (ψ' (K s b)) - b‖ ≤
          ‖φ (ψ' (K s b)) - φ (ψ' b)‖ + ‖φ (ψ' b) - φ (ψ b)‖ + ‖φ (ψ b) - b‖ := by
        have h := (norm_add_le (φ (ψ' (K s b)) - φ (ψ' b))
          ((φ (ψ' b) - φ (ψ b)) + (φ (ψ b) - b))).trans
          (add_le_add le_rfl (norm_add_le _ _))
        have heq : (φ (ψ' (K s b)) - φ (ψ' b)) + ((φ (ψ' b) - φ (ψ b)) + (φ (ψ b) - b)) =
            φ (ψ' (K s b)) - b := by abel
        rw [heq] at h; linarith
      linarith
    · -- Segment 2: `φ (H' s (ψ b))`
      let s : I := clampUnit (3 * (r : ℝ) - 1)
      change ‖φ (H' s (ψ b)) - b‖ < 3 * δK + 2 * ε
      have h1 : ‖φ (H' s (ψ b)) - φ (ψ b)‖ ≤ ‖H' s (ψ b) - ψ b‖ :=
        starAlgHom_norm_sub_le φ (H' s (ψ b)) (ψ b)
      have h1' : ‖H' s (ψ b) - ψ b‖ < 2 * ε := hH'_osc s (ψ b) (hG_sub b hb)
      have h2 : ‖φ (ψ b) - b‖ < δK := by simpa [hK0] using hK_osc 0 b hb
      have htri : ‖φ (H' s (ψ b)) - b‖ ≤ ‖φ (H' s (ψ b)) - φ (ψ b)‖ + ‖φ (ψ b) - b‖ := by
        simpa using norm_add_le (φ (H' s (ψ b)) - φ (ψ b)) (φ (ψ b) - b)
      linarith
    · -- Segment 3: `K s b`
      have h1 := hK_osc (clampUnit (3 * (r : ℝ) - 2)) b hb
      linarith
  have hw_move : ∀ a ∈ F_next, ∀ {δH : ℝ}, (∀ r : I, ‖H r a - a‖ < δH) →
      ∀ r : I, ‖(w r : A) * a * star (w r : A) - a‖ < 2 * δH + ε := by
    intro a ha δH hH_a r
    have h1 : ‖(w r : A) * a * star (w r : A) - (w r : A) * H 0 a * star (w r : A)‖ =
        ‖H 0 a - a‖ := by
      have hid : (w r : A) * a * star (w r : A) - (w r : A) * H 0 a * star (w r : A) =
          (w r : A) * (a - H 0 a) * star (w r : A) := by noncomm_ring
      rw [hid, norm_unitaryConj, norm_sub_rev]
    have h1' : ‖H 0 a - a‖ < δH := hH_a 0
    have h2 : ‖(w r : A) * H 0 a * star (w r : A) - H r a‖ < ε := hw_est r a ha
    have h3 : ‖H r a - a‖ < δH := hH_a r
    have htri : ‖(w r : A) * a * star (w r : A) - a‖ ≤
        ‖(w r : A) * a * star (w r : A) - (w r : A) * H 0 a * star (w r : A)‖ +
        ‖(w r : A) * H 0 a * star (w r : A) - H r a‖ + ‖H r a - a‖ := by
      have h := (norm_add_le ((w r : A) * a * star (w r : A) - (w r : A) * H 0 a * star (w r : A))
        (((w r : A) * H 0 a * star (w r : A) - H r a) + (H r a - a))).trans
        (add_le_add le_rfl (norm_add_le _ _))
      have heq : ((w r : A) * a * star (w r : A) - (w r : A) * H 0 a * star (w r : A)) +
          (((w r : A) * H 0 a * star (w r : A) - H r a) + (H r a - a)) =
          (w r : A) * a * star (w r : A) - a := by abel
      rw [heq] at h; linarith
    linarith
  exact ⟨w, H', K', hw_cont, hw0, hH'_cont, hH'0, hH'1, hK'_cont, hK'0, hK'1,
    hH'_osc, hK'_osc, hψ'_move, hw_move⟩

end WhiskeringHalfStep

/-- Geometric error schedule `δ n = (1 / 10) ^ n` for the alternating homotopy intertwining. -/
def intertwineTol (n : ℕ) : ℝ := (1 / 10 : ℝ) ^ n

lemma intertwineTol_pos (n : ℕ) : 0 < intertwineTol n := by
  dsimp only [intertwineTol]; positivity

lemma intertwineTol_succ (n : ℕ) : intertwineTol (n + 1) = intertwineTol n / 10 := by
  dsimp only [intertwineTol]; ring

/-- State carried at step `n` of the continuous homotopy intertwining recursion. -/
structure IntertwineState (A B : Type*) [CStarAlgebra A] [CStarAlgebra B] (n : ℕ) where
  /-- Current unital `*-homomorphism` from `A` to `B`. -/
  φ : A →⋆ₐ[ℂ] B
  /-- Current unital `*-homomorphism` from `B` to `A`. -/
  ψ : B →⋆ₐ[ℂ] A
  /-- Pointwise continuous homotopy from `ψ ∘ φ` to `id_A`. -/
  H : I → (A →⋆ₐ[ℂ] A)
  hH_cont : ∀ a, Continuous fun r ↦ H r a
  hH0 : H 0 = ψ.comp φ
  hH1 : H 1 = StarAlgHom.id ℂ A
  /-- Pointwise continuous homotopy from `φ ∘ ψ` to `id_B`. -/
  K : I → (B →⋆ₐ[ℂ] B)
  hK_cont : ∀ b, Continuous fun r ↦ K r b
  hK0 : K 0 = φ.comp ψ
  hK1 : K 1 = StarAlgHom.id ℂ B
  /-- Finite test set in `A` controlled at step `n`. -/
  F : Finset A
  /-- Finite test set in `B` controlled at step `n`. -/
  G : Finset B
  hH_osc : ∀ r : I, ∀ a ∈ F, ‖H r a - a‖ < intertwineTol n
  hK_osc : ∀ r : I, ∀ b ∈ G, ‖K r b - b‖ < intertwineTol n
  hφ_approx : ∀ a ∈ F, ∃ b ∈ G, ‖φ a - b‖ < 2 * intertwineTol n

section ContinuousIntertwining

variable {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]

/-- Single full alternating step `n → n + 1` of the continuous homotopy intertwining. -/
theorem intertwineStep (hBA : HasBasicHomotopyPath A A) (hBB : HasBasicHomotopyPath B B)
    (aSeq : ℕ → A) (bSeq : ℕ → B) {n : ℕ} (S : IntertwineState A B n) :
    ∃ (S' : IntertwineState A B (n + 1)) (v : I → unitary B),
      Continuous v ∧ v 0 = 1 ∧ S'.φ = conjStarAlgHom (v 1) S.φ ∧
      S.F ⊆ S'.F ∧ aSeq n ∈ S'.F ∧ S.G ⊆ S'.G ∧ bSeq n ∈ S'.G ∧
      (∀ b ∈ S.G, ‖S'.ψ b - S.ψ b‖ < 2 * intertwineTol n) ∧
      (∀ a ∈ S.F, ∀ r : I,
        ‖(v r : B) * S.φ a * star (v r : B) - S.φ a‖ < 11 * intertwineTol n) := by
  classical
  let F_next : Finset A := S.F ∪ {aSeq n} ∪ S.G.image S.ψ
  have hF_sub : S.F ⊆ F_next := fun x hx ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have ha_mem : aSeq n ∈ F_next :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hψG_sub : ∀ b ∈ S.G, S.ψ b ∈ F_next := fun b hb ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem S.ψ hb)
  let ε₁ : ℝ := intertwineTol (n + 1) / 20
  have hε₁ : 0 < ε₁ := by have := intertwineTol_pos (n + 1); positivity
  -- Half-step 1 on `A`
  obtain ⟨w, H', K', _, _, hH'_cont, hH'0, hH'1, hK'_cont, hK'0, hK'1,
      hH'_osc, hK'_osc, hψ'_move, _⟩ :=
    homotopy_intertwine_halfStep hBA S.φ S.ψ S.H S.hH_cont S.hH0 S.hH1
      S.K S.hK_cont S.hK0 S.hK1 S.G (intertwineTol_pos n) S.hK_osc F_next hψG_sub hε₁
  let ψ' : B →⋆ₐ[ℂ] A := conjStarAlgHom (w 1) S.ψ
  -- Half-step 2 on `B`
  let G_next : Finset B := S.G ∪ {bSeq n} ∪ F_next.image S.φ
  have hG_sub : S.G ⊆ G_next := fun y hy ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ hy)
  have hb_mem : bSeq n ∈ G_next :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  have hφF_sub : ∀ a ∈ F_next, S.φ a ∈ G_next := fun a ha ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem S.φ ha)
  let ε₂ : ℝ := intertwineTol (n + 1) / 20
  have hε₂ : 0 < ε₂ := by have := intertwineTol_pos (n + 1); positivity
  obtain ⟨v, K'', H'', hv_cont, hv0, hK''_cont, hK''0, hK''1, hH''_cont, hH''0, hH''1,
      hK''_osc, hH''_osc, hφ'_move, hv_move⟩ :=
    homotopy_intertwine_halfStep hBB ψ' S.φ K' hK'_cont hK'0 hK'1
      H' hH'_cont hH'0 hH'1 F_next (by positivity : 0 < 2 * ε₁) hH'_osc G_next hφF_sub hε₂
  let φ' : A →⋆ₐ[ℂ] B := conjStarAlgHom (v 1) S.φ
  have hδn1 : intertwineTol (n + 1) = intertwineTol n / 10 := intertwineTol_succ n
  have hδpos : 0 < intertwineTol n := intertwineTol_pos n
  have hS'_H_osc : ∀ r : I, ∀ a ∈ F_next, ‖H'' r a - a‖ < intertwineTol (n + 1) := by
    intro r a ha
    have h := hH''_osc r a ha
    dsimp only [ε₁, ε₂] at h; linarith
  have hS'_K_osc : ∀ r : I, ∀ b ∈ G_next, ‖K'' r b - b‖ < intertwineTol (n + 1) := by
    intro r b hb
    have h := hK''_osc r b hb
    dsimp only [ε₂] at h; linarith
  have hS'_approx : ∀ a ∈ F_next, ∃ b ∈ G_next, ‖φ' a - b‖ < 2 * intertwineTol (n + 1) := by
    intro a ha
    refine ⟨S.φ a, hφF_sub a ha, ?_⟩
    have h := hφ'_move a ha
    dsimp only [ε₁, ε₂] at h
    change ‖conjStarAlgHom (v 1) S.φ a - S.φ a‖ < _
    linarith
  let S' : IntertwineState A B (n + 1) :=
    { φ := φ', ψ := ψ', H := H'', hH_cont := hH''_cont, hH0 := hH''0, hH1 := hH''1,
      K := K'', hK_cont := hK''_cont, hK0 := hK''0, hK1 := hK''1,
      F := F_next, G := G_next, hH_osc := hS'_H_osc, hK_osc := hS'_K_osc,
      hφ_approx := hS'_approx }
  refine ⟨S', v, hv_cont, hv0, rfl, hF_sub, ha_mem, hG_sub, hb_mem, ?_, ?_⟩
  · intro b hb
    have h := hψ'_move b hb
    dsimp only [ε₁] at h
    change ‖conjStarAlgHom (w 1) S.ψ b - S.ψ b‖ < _
    linarith
  · intro a ha r
    obtain ⟨b₀, hb₀_G, hclose⟩ := S.hφ_approx a ha
    have hb₀_next : b₀ ∈ G_next := hG_sub hb₀_G
    have hvm := hv_move b₀ hb₀_next (fun s ↦ hK'_osc s b₀ hb₀_G) r
    have h1 : ‖(v r : B) * S.φ a * star (v r : B) - (v r : B) * b₀ * star (v r : B)‖ =
        ‖S.φ a - b₀‖ := by
      have hid : (v r : B) * S.φ a * star (v r : B) - (v r : B) * b₀ * star (v r : B) =
          (v r : B) * (S.φ a - b₀) * star (v r : B) := by noncomm_ring
      rw [hid, norm_unitaryConj]
    have htri : ‖(v r : B) * S.φ a * star (v r : B) - S.φ a‖ ≤
        ‖(v r : B) * S.φ a * star (v r : B) - (v r : B) * b₀ * star (v r : B)‖ +
        ‖(v r : B) * b₀ * star (v r : B) - b₀‖ + ‖b₀ - S.φ a‖ := by
      have h := (norm_add_le ((v r : B) * S.φ a * star (v r : B) - (v r : B) * b₀ * star (v r : B))
        (((v r : B) * b₀ * star (v r : B) - b₀) + (b₀ - S.φ a))).trans
        (add_le_add le_rfl (norm_add_le _ _))
      have heq : ((v r : B) * S.φ a * star (v r : B) - (v r : B) * b₀ * star (v r : B)) +
          (((v r : B) * b₀ * star (v r : B) - b₀) + (b₀ - S.φ a)) =
          (v r : B) * S.φ a * star (v r : B) - S.φ a := by abel
      rw [heq] at h; linarith
    rw [h1, norm_sub_rev b₀] at htri
    dsimp only [ε₁, ε₂] at hvm
    linarith

/-- **Continuous Homotopy Intertwining**:
if `A` and `B` are separable unital `C*`-algebras satisfying `HasBasicHomotopyPath A A` and
`HasBasicHomotopyPath B B`, then every unital homotopy equivalence `f : A →⋆ₐ[ℂ] B` is strongly
asymptotically unitarily equivalent (hence homotopic) to a unital `*`-isomorphism
`Φ : A ≃⋆ₐ[ℂ] B`. -/
theorem exists_starAlgEquiv_homotopic_of_hasBasicHomotopyPath
    [SeparableSpace A] [SeparableSpace B]
    (hBA : HasBasicHomotopyPath A A) (hBB : HasBasicHomotopyPath B B)
    {f : A →⋆ₐ[ℂ] B} (hf : IsUnitalHomotopyEquiv f) :
    ∃ Φ : A ≃⋆ₐ[ℂ] B, HomotopicStarAlgHom Φ.toStarAlgHom f := by
  classical
  rcases hf with ⟨g, ⟨H₀, hH₀_cont, hH₀0, hH₀1⟩, ⟨K₀, hK₀_cont, hK₀0, hK₀1⟩⟩
  have _ : Nonempty A := ⟨0⟩
  have _ : Nonempty B := ⟨0⟩
  obtain ⟨aSeq, ha_dense⟩ := TopologicalSpace.exists_dense_seq A
  obtain ⟨bSeq, hb_dense⟩ := TopologicalSpace.exists_dense_seq B
  let S₀ : IntertwineState A B 0 :=
    { φ := f, ψ := g, H := H₀, hH_cont := hH₀_cont, hH0 := hH₀0, hH1 := hH₀1,
      K := K₀, hK_cont := hK₀_cont, hK0 := hK₀0, hK1 := hK₀1,
      F := ∅, G := ∅,
      hH_osc := fun _ _ ha ↦ (Finset.notMem_empty _ ha).elim,
      hK_osc := fun _ _ hb ↦ (Finset.notMem_empty _ hb).elim,
      hφ_approx := fun _ ha ↦ (Finset.notMem_empty _ ha).elim }
  let stepFn : ∀ (n : ℕ) (St : IntertwineState A B n),
      { p : IntertwineState A B (n + 1) × (I → unitary B) //
        Continuous p.2 ∧ p.2 0 = 1 ∧ p.1.φ = conjStarAlgHom (p.2 1) St.φ ∧
        St.F ⊆ p.1.F ∧ aSeq n ∈ p.1.F ∧ St.G ⊆ p.1.G ∧ bSeq n ∈ p.1.G ∧
        (∀ b ∈ St.G, ‖p.1.ψ b - St.ψ b‖ < 2 * intertwineTol n) ∧
        (∀ a ∈ St.F, ∀ r : I,
          ‖(p.2 r : B) * St.φ a * star (p.2 r : B) - St.φ a‖ < 11 * intertwineTol n) } :=
    fun n St ↦
      let hex := intertwineStep hBA hBB aSeq bSeq St
      ⟨(Classical.choose hex, Classical.choose (Classical.choose_spec hex)),
        Classical.choose_spec (Classical.choose_spec hex)⟩
  let S : (n : ℕ) → IntertwineState A B n :=
    Nat.rec S₀ fun n prev ↦ (stepFn n prev).val.1
  let v : ℕ → I → unitary B := fun n ↦ (stepFn n (S n)).val.2
  have hv_cont : ∀ n, Continuous (v n) := fun n ↦ (stepFn n (S n)).property.1
  have hv0 : ∀ n, v n 0 = 1 := fun n ↦ (stepFn n (S n)).property.2.1
  have hφ_succ : ∀ n, (S (n + 1)).φ = conjStarAlgHom (v n 1) (S n).φ :=
    fun n ↦ (stepFn n (S n)).property.2.2.1
  have hF_mono : ∀ n, (S n).F ⊆ (S (n + 1)).F := fun n ↦ (stepFn n (S n)).property.2.2.2.1
  have ha_in : ∀ n, aSeq n ∈ (S (n + 1)).F := fun n ↦ (stepFn n (S n)).property.2.2.2.2.1
  have hG_mono : ∀ n, (S n).G ⊆ (S (n + 1)).G := fun n ↦ (stepFn n (S n)).property.2.2.2.2.2.1
  have hb_in : ∀ n, bSeq n ∈ (S (n + 1)).G := fun n ↦ (stepFn n (S n)).property.2.2.2.2.2.2.1
  have hψ_move : ∀ n, ∀ b ∈ (S n).G, ‖(S (n + 1)).ψ b - (S n).ψ b‖ < 2 * intertwineTol n :=
    fun n ↦ (stepFn n (S n)).property.2.2.2.2.2.2.2.1
  have hv_move : ∀ n, ∀ a ∈ (S n).F, ∀ r : I,
      ‖(v n r : B) * (S n).φ a * star (v n r : B) - (S n).φ a‖ < 11 * intertwineTol n :=
    fun n ↦ (stepFn n (S n)).property.2.2.2.2.2.2.2.2
  have hF_le : ∀ {m n : ℕ}, m ≤ n → (S m).F ⊆ (S n).F := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact ih.trans (hF_mono _)
  have hG_le : ∀ {m n : ℕ}, m ≤ n → (S m).G ⊆ (S n).G := by
    intro m n hmn
    induction hmn with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact ih.trans (hG_mono _)
  have hφ_glue : ∀ n, (S n).φ = conjStarAlgHom (glueUnitarySeq v n) f := by
    intro n
    induction n with
    | zero => ext a; simp [S, S₀]
    | succ n ih =>
      rw [hφ_succ n, ih]
      ext a; simp [star_mul, mul_assoc]
  -- Pointwise Cauchy on dense sequences `aSeq` and `bSeq`, then on all `A` and `B`
  have hφ_cauchy_seq : ∀ k : ℕ, CauchySeq fun n ↦ (S n).φ (aSeq k) := by
    intro k
    have hshift : CauchySeq fun m ↦ (S (m + (k + 1))).φ (aSeq k) := by
      refine cauchySeq_of_le_geometric (1 / 10 : ℝ) (11 * intertwineTol (k + 1)) (by norm_num)
        fun m ↦ ?_
      rw [dist_eq_norm, norm_sub_rev, show m + 1 + (k + 1) = (m + (k + 1)) + 1 by omega,
        hφ_succ (m + (k + 1))]
      have hmem : aSeq k ∈ (S (m + (k + 1))).F := hF_le (Nat.le_add_left (k + 1) m) (ha_in k)
      have h1 := (hv_move (m + (k + 1)) (aSeq k) hmem 1).le
      have hpow : intertwineTol (m + (k + 1)) = intertwineTol (k + 1) * (1 / 10 : ℝ) ^ m := by
        dsimp only [intertwineTol]; rw [← pow_add, add_comm]
      rw [hpow] at h1
      simpa [conjStarAlgHom_apply, mul_assoc] using h1
    rw [Metric.cauchySeq_iff] at hshift ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hshift ε hε
    refine ⟨N + (k + 1), fun m hm n hn ↦ ?_⟩
    have h := hN (m - (k + 1)) (by omega) (n - (k + 1)) (by omega)
    rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h
  have hψ_cauchy_seq : ∀ k : ℕ, CauchySeq fun n ↦ (S n).ψ (bSeq k) := by
    intro k
    have hshift : CauchySeq fun m ↦ (S (m + (k + 1))).ψ (bSeq k) := by
      refine cauchySeq_of_le_geometric (1 / 10 : ℝ) (2 * intertwineTol (k + 1)) (by norm_num)
        fun m ↦ ?_
      rw [dist_eq_norm, norm_sub_rev, show m + 1 + (k + 1) = (m + (k + 1)) + 1 by omega]
      have hmem : bSeq k ∈ (S (m + (k + 1))).G := hG_le (Nat.le_add_left (k + 1) m) (hb_in k)
      have h1 := (hψ_move (m + (k + 1)) (bSeq k) hmem).le
      have hpow : intertwineTol (m + (k + 1)) = intertwineTol (k + 1) * (1 / 10 : ℝ) ^ m := by
        dsimp only [intertwineTol]; rw [← pow_add, add_comm]
      rw [hpow] at h1
      linarith
    rw [Metric.cauchySeq_iff] at hshift ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hshift ε hε
    refine ⟨N + (k + 1), fun m hm n hn ↦ ?_⟩
    have h := hN (m - (k + 1)) (by omega) (n - (k + 1)) (by omega)
    rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h
  have hφ_lim_ex : ∀ a : A, ∃ b : B, Tendsto (fun n ↦ (S n).φ a) atTop (𝓝 b) := fun a ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨y, hy_dist, k, rfl⟩ := Metric.dense_iff.mp ha_dense a (ε / 3) (by linarith)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hφ_cauchy_seq k) (ε / 3) (by linarith)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hdist : ‖a - aSeq k‖ < ε / 3 := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy_dist
    have h1 : ‖(S m).φ a - (S m).φ (aSeq k)‖ ≤ ‖a - aSeq k‖ := starAlgHom_norm_sub_le _ _ _
    have h2 : ‖(S m).φ (aSeq k) - (S n).φ (aSeq k)‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN m hm n hn
    have h3 : ‖(S n).φ (aSeq k) - (S n).φ a‖ ≤ ‖a - aSeq k‖ := by
      rw [norm_sub_rev]; exact starAlgHom_norm_sub_le _ _ _
    have htri : ‖(S m).φ a - (S n).φ a‖ ≤
        ‖(S m).φ a - (S m).φ (aSeq k)‖ + ‖(S m).φ (aSeq k) - (S n).φ (aSeq k)‖ +
        ‖(S n).φ (aSeq k) - (S n).φ a‖ := by
      have h := (norm_add_le ((S m).φ a - (S m).φ (aSeq k))
        (((S m).φ (aSeq k) - (S n).φ (aSeq k)) + ((S n).φ (aSeq k) - (S n).φ a))).trans
        (add_le_add le_rfl (norm_add_le _ _))
      have heq : ((S m).φ a - (S m).φ (aSeq k)) +
          (((S m).φ (aSeq k) - (S n).φ (aSeq k)) + ((S n).φ (aSeq k) - (S n).φ a)) =
          (S m).φ a - (S n).φ a := by abel
      rw [heq] at h; linarith
    linarith
  have hψ_lim_ex : ∀ b : B, ∃ a : A, Tendsto (fun n ↦ (S n).ψ b) atTop (𝓝 a) := fun b ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨y, hy_dist, k, rfl⟩ := Metric.dense_iff.mp hb_dense b (ε / 3) (by linarith)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hψ_cauchy_seq k) (ε / 3) (by linarith)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hdist : ‖b - bSeq k‖ < ε / 3 := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy_dist
    have h1 : ‖(S m).ψ b - (S m).ψ (bSeq k)‖ ≤ ‖b - bSeq k‖ := starAlgHom_norm_sub_le _ _ _
    have h2 : ‖(S m).ψ (bSeq k) - (S n).ψ (bSeq k)‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN m hm n hn
    have h3 : ‖(S n).ψ (bSeq k) - (S n).ψ b‖ ≤ ‖b - bSeq k‖ := by
      rw [norm_sub_rev]; exact starAlgHom_norm_sub_le _ _ _
    have htri : ‖(S m).ψ b - (S n).ψ b‖ ≤
        ‖(S m).ψ b - (S m).ψ (bSeq k)‖ + ‖(S m).ψ (bSeq k) - (S n).ψ (bSeq k)‖ +
        ‖(S n).ψ (bSeq k) - (S n).ψ b‖ := by
      have h := (norm_add_le ((S m).ψ b - (S m).ψ (bSeq k))
        (((S m).ψ (bSeq k) - (S n).ψ (bSeq k)) + ((S n).ψ (bSeq k) - (S n).ψ b))).trans
        (add_le_add le_rfl (norm_add_le _ _))
      have heq : ((S m).ψ b - (S m).ψ (bSeq k)) +
          (((S m).ψ (bSeq k) - (S n).ψ (bSeq k)) + ((S n).ψ (bSeq k) - (S n).ψ b)) =
          (S m).ψ b - (S n).ψ b := by abel
      rw [heq] at h; linarith
    linarith
  -- Construct limit unital `*`-homomorphisms `Φ` and `Ψ`
  let Φpack := starAlgHomOfPointwiseLimit (fun n ↦ (S n).φ) hφ_lim_ex
  let Ψpack := starAlgHomOfPointwiseLimit (fun n ↦ (S n).ψ) hψ_lim_ex
  let Φ : A →⋆ₐ[ℂ] B := Φpack.val
  let Ψ : B →⋆ₐ[ℂ] A := Ψpack.val
  have hΦ_lim : ∀ a, Tendsto (fun n ↦ (S n).φ a) atTop (𝓝 (Φ a)) := Φpack.property
  have hΨ_lim : ∀ b, Tendsto (fun n ↦ (S n).ψ b) atTop (𝓝 (Ψ b)) := Ψpack.property
  -- Prove `Ψ (Φ a) = a` for all `a : A`
  have hleft_seq : ∀ k : ℕ, Ψ (Φ (aSeq k)) = aSeq k := fun k ↦ by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hΨ_lim (Φ (aSeq k))) (ε / 3) (by linarith)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hΦ_lim (aSeq k)) (ε / 3) (by linarith)
    obtain ⟨N₃, hN₃⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 3 by linarith)
      (by norm_num : (1 / 10 : ℝ) < 1)
    let n : ℕ := max (max N₁ N₂) (max N₃ (k + 1))
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
    have hn3 : N₃ ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
    have hnk : k + 1 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1 : ‖Ψ (Φ (aSeq k)) - (S n).ψ (Φ (aSeq k))‖ < ε / 3 := by
      rw [norm_sub_rev]; simpa [dist_eq_norm] using hN₁ n hn1
    have h2 : ‖(S n).ψ (Φ (aSeq k)) - (S n).ψ ((S n).φ (aSeq k))‖ < ε / 3 := by
      refine (starAlgHom_norm_sub_le (S n).ψ _ _).trans_lt ?_
      rw [norm_sub_rev]; simpa [dist_eq_norm] using hN₂ n hn2
    have h3 : ‖(S n).ψ ((S n).φ (aSeq k)) - aSeq k‖ < ε / 3 := by
      have hmem : aSeq k ∈ (S n).F := hF_le hnk (ha_in k)
      have hosc := (S n).hH_osc 0 (aSeq k) hmem
      rw [(S n).hH0] at hosc
      have hpow : intertwineTol n ≤ (1 / 10 : ℝ) ^ N₃ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn3
      exact hosc.trans_le (hpow.trans hN₃.le)
    rw [dist_eq_norm]
    have htri : ‖Ψ (Φ (aSeq k)) - aSeq k‖ ≤
        ‖Ψ (Φ (aSeq k)) - (S n).ψ (Φ (aSeq k))‖ +
        ‖(S n).ψ (Φ (aSeq k)) - (S n).ψ ((S n).φ (aSeq k))‖ +
        ‖(S n).ψ ((S n).φ (aSeq k)) - aSeq k‖ := by
      have h := (norm_add_le (Ψ (Φ (aSeq k)) - (S n).ψ (Φ (aSeq k)))
        (((S n).ψ (Φ (aSeq k)) - (S n).ψ ((S n).φ (aSeq k))) +
          ((S n).ψ ((S n).φ (aSeq k)) - aSeq k))).trans
        (add_le_add le_rfl (norm_add_le _ _))
      have heq : (Ψ (Φ (aSeq k)) - (S n).ψ (Φ (aSeq k))) +
          (((S n).ψ (Φ (aSeq k)) - (S n).ψ ((S n).φ (aSeq k))) +
            ((S n).ψ ((S n).φ (aSeq k)) - aSeq k)) = Ψ (Φ (aSeq k)) - aSeq k := by abel
      rw [heq] at h; linarith
    linarith
  have hleft : ∀ a : A, Ψ (Φ a) = a := fun a ↦ by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨y, hy_dist, k, rfl⟩ := Metric.dense_iff.mp ha_dense a (ε / 2) (by linarith)
    have hdist : ‖a - aSeq k‖ < ε / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy_dist
    rw [dist_eq_norm]
    have h1 : ‖Ψ (Φ a) - Ψ (Φ (aSeq k))‖ ≤ ‖a - aSeq k‖ :=
      starAlgHom_norm_sub_le (Ψ.comp Φ) a (aSeq k)
    have htri : ‖Ψ (Φ a) - a‖ ≤ ‖Ψ (Φ a) - Ψ (Φ (aSeq k))‖ + ‖aSeq k - a‖ := by
      have h := norm_add_le (Ψ (Φ a) - Ψ (Φ (aSeq k))) (Ψ (Φ (aSeq k)) - a)
      rw [sub_add_sub_cancel] at h
      simpa [hleft_seq k] using h
    rw [norm_sub_rev (aSeq k)] at htri
    linarith
  -- Symmetrically prove `Φ (Ψ b) = b` for all `b : B`
  have hright_seq : ∀ k : ℕ, Φ (Ψ (bSeq k)) = bSeq k := fun k ↦ by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hΦ_lim (Ψ (bSeq k))) (ε / 3) (by linarith)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hΨ_lim (bSeq k)) (ε / 3) (by linarith)
    obtain ⟨N₃, hN₃⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 3 by linarith)
      (by norm_num : (1 / 10 : ℝ) < 1)
    let n : ℕ := max (max N₁ N₂) (max N₃ (k + 1))
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
    have hn3 : N₃ ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
    have hnk : k + 1 ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1 : ‖Φ (Ψ (bSeq k)) - (S n).φ (Ψ (bSeq k))‖ < ε / 3 := by
      rw [norm_sub_rev]; simpa [dist_eq_norm] using hN₁ n hn1
    have h2 : ‖(S n).φ (Ψ (bSeq k)) - (S n).φ ((S n).ψ (bSeq k))‖ < ε / 3 := by
      refine (starAlgHom_norm_sub_le (S n).φ _ _).trans_lt ?_
      rw [norm_sub_rev]; simpa [dist_eq_norm] using hN₂ n hn2
    have h3 : ‖(S n).φ ((S n).ψ (bSeq k)) - bSeq k‖ < ε / 3 := by
      have hmem : bSeq k ∈ (S n).G := hG_le hnk (hb_in k)
      have hosc := (S n).hK_osc 0 (bSeq k) hmem
      rw [(S n).hK0] at hosc
      have hpow : intertwineTol n ≤ (1 / 10 : ℝ) ^ N₃ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn3
      exact hosc.trans_le (hpow.trans hN₃.le)
    rw [dist_eq_norm]
    have htri : ‖Φ (Ψ (bSeq k)) - bSeq k‖ ≤
        ‖Φ (Ψ (bSeq k)) - (S n).φ (Ψ (bSeq k))‖ +
        ‖(S n).φ (Ψ (bSeq k)) - (S n).φ ((S n).ψ (bSeq k))‖ +
        ‖(S n).φ ((S n).ψ (bSeq k)) - bSeq k‖ := by
      have h := (norm_add_le (Φ (Ψ (bSeq k)) - (S n).φ (Ψ (bSeq k)))
        (((S n).φ (Ψ (bSeq k)) - (S n).φ ((S n).ψ (bSeq k))) +
          ((S n).φ ((S n).ψ (bSeq k)) - bSeq k))).trans
        (add_le_add le_rfl (norm_add_le _ _))
      have heq : (Φ (Ψ (bSeq k)) - (S n).φ (Ψ (bSeq k))) +
          (((S n).φ (Ψ (bSeq k)) - (S n).φ ((S n).ψ (bSeq k))) +
            ((S n).φ ((S n).ψ (bSeq k)) - bSeq k)) = Φ (Ψ (bSeq k)) - bSeq k := by abel
      rw [heq] at h; linarith
    linarith
  have hright : ∀ b : B, Φ (Ψ b) = b := fun b ↦ by
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨y, hy_dist, k, rfl⟩ := Metric.dense_iff.mp hb_dense b (ε / 2) (by linarith)
    have hdist : ‖b - bSeq k‖ < ε / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy_dist
    rw [dist_eq_norm]
    have h1 : ‖Φ (Ψ b) - Φ (Ψ (bSeq k))‖ ≤ ‖b - bSeq k‖ :=
      starAlgHom_norm_sub_le (Φ.comp Ψ) b (bSeq k)
    have htri : ‖Φ (Ψ b) - b‖ ≤ ‖Φ (Ψ b) - Φ (Ψ (bSeq k))‖ + ‖bSeq k - b‖ := by
      have h := norm_add_le (Φ (Ψ b) - Φ (Ψ (bSeq k))) (Φ (Ψ (bSeq k)) - b)
      rw [sub_add_sub_cancel] at h
      simpa [hright_seq k] using h
    rw [norm_sub_rev (bSeq k)] at htri
    linarith
  let e : A ≃⋆ₐ[ℂ] B := StarAlgEquiv.ofStarAlgHom Φ Ψ (StarAlgHom.ext hleft) (StarAlgHom.ext hright)
  -- Prove `StrongAsympUnitaryEquiv f e.toStarAlgHom` via `W := concatUnitaryPaths v`
  let W : ℝ → unitary B := concatUnitaryPaths v
  have hstrong : StrongAsympUnitaryEquiv f e.toStarAlgHom := by
    refine ⟨W, continuous_concatUnitaryPaths v hv_cont hv0, concatUnitaryPaths_zero v, ?_⟩
    have hlim_seq : ∀ k : ℕ,
        Tendsto (fun t : ℝ ↦ (W t : B) * f (aSeq k) * star (W t : B)) atTop (𝓝 (Φ (aSeq k))) := by
      intro k
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hΦ_lim (aSeq k)) (ε / 2) (by linarith)
      obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 22 by linarith)
        (by norm_num : (1 / 10 : ℝ) < 1)
      let N : ℕ := max (max N₁ N₂) (k + 1)
      refine ⟨(N : ℝ), fun t ht ↦ ?_⟩
      have ht_nn : 0 ≤ t := le_trans (Nat.cast_nonneg N) ht
      let n : ℕ := Nat.floor t
      have hn_ge : N ≤ n := (Nat.le_floor_iff ht_nn).mpr ht
      have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge
      have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge
      have hnk : k + 1 ≤ n := le_trans (le_max_right _ _) hn_ge
      let s : I := clampUnit (t - (n : ℝ))
      have hWt : W t = v n s * glueUnitarySeq v n :=
        concatUnitaryPaths_eq_on v hv0 n (Nat.floor_le ht_nn) (Nat.lt_floor_add_one t).le
      have hLHS : (W t : B) * f (aSeq k) * star (W t : B) =
          (v n s : B) * (S n).φ (aSeq k) * star (v n s : B) := by
        rw [hWt, hφ_glue n]; simp [star_mul, mul_assoc]
      have h1 : ‖(v n s : B) * (S n).φ (aSeq k) * star (v n s : B) - (S n).φ (aSeq k)‖ <
          ε / 2 := by
        have hmem : aSeq k ∈ (S n).F := hF_le hnk (ha_in k)
        have hm := hv_move n (aSeq k) hmem s
        have hpow : intertwineTol n ≤ (1 / 10 : ℝ) ^ N₂ :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hn2
        linarith
      have h2 : ‖(S n).φ (aSeq k) - Φ (aSeq k)‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN₁ n hn1
      rw [dist_eq_norm, hLHS]
      have htri : ‖(v n s : B) * (S n).φ (aSeq k) * star (v n s : B) - Φ (aSeq k)‖ ≤
          ‖(v n s : B) * (S n).φ (aSeq k) * star (v n s : B) - (S n).φ (aSeq k)‖ +
          ‖(S n).φ (aSeq k) - Φ (aSeq k)‖ := by
        simpa using norm_add_le
          ((v n s : B) * (S n).φ (aSeq k) * star (v n s : B) - (S n).φ (aSeq k))
          ((S n).φ (aSeq k) - Φ (aSeq k))
      linarith
    intro a
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨y, hy_dist, k, rfl⟩ := Metric.dense_iff.mp ha_dense a (ε / 3) (by linarith)
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (hlim_seq k) (ε / 3) (by linarith)
    refine ⟨T, fun t ht ↦ ?_⟩
    rw [dist_eq_norm]
    have hdist : ‖a - aSeq k‖ < ε / 3 := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy_dist
    have h1 : ‖(W t : B) * f a * star (W t : B) - (W t : B) * f (aSeq k) * star (W t : B)‖ ≤
        ‖a - aSeq k‖ := by
      have hid : (W t : B) * f a * star (W t : B) - (W t : B) * f (aSeq k) * star (W t : B) =
          (W t : B) * f (a - aSeq k) * star (W t : B) := by rw [map_sub]; noncomm_ring
      rw [hid, norm_unitaryConj]
      exact NonUnitalStarAlgHom.norm_apply_le f.toNonUnitalStarAlgHom (a - aSeq k)
    have h2 : ‖(W t : B) * f (aSeq k) * star (W t : B) - Φ (aSeq k)‖ < ε / 3 := by
      simpa [dist_eq_norm] using hT t ht
    have h3 : ‖Φ (aSeq k) - Φ a‖ ≤ ‖a - aSeq k‖ := by
      rw [norm_sub_rev]; exact starAlgHom_norm_sub_le Φ a (aSeq k)
    have htri : ‖(W t : B) * f a * star (W t : B) - Φ a‖ ≤
        ‖(W t : B) * f a * star (W t : B) - (W t : B) * f (aSeq k) * star (W t : B)‖ +
        ‖(W t : B) * f (aSeq k) * star (W t : B) - Φ (aSeq k)‖ + ‖Φ (aSeq k) - Φ a‖ := by
      have h := (norm_add_le
        ((W t : B) * f a * star (W t : B) - (W t : B) * f (aSeq k) * star (W t : B))
        (((W t : B) * f (aSeq k) * star (W t : B) - Φ (aSeq k)) + (Φ (aSeq k) - Φ a))).trans
        (add_le_add le_rfl (norm_add_le _ _))
      have heq : ((W t : B) * f a * star (W t : B) - (W t : B) * f (aSeq k) * star (W t : B)) +
          (((W t : B) * f (aSeq k) * star (W t : B) - Φ (aSeq k)) + (Φ (aSeq k) - Φ a)) =
          (W t : B) * f a * star (W t : B) - Φ a := by abel
      rw [heq] at h; linarith
    change ‖(W t : B) * f a * star (W t : B) - Φ a‖ < ε
    linarith
  exact ⟨e, (StrongAsympUnitaryEquiv.homotopicStarAlgHom hstrong).symm⟩

end ContinuousIntertwining

/-- **Kirchberg--Phillips UCT-free homotopy classification theorem** (pure-proof in Lean with
standard axioms):
every unital homotopy equivalence `f : A →⋆ₐ[ℂ] B` between unital Kirchberg algebras is homotopic
to a unital `*`-isomorphism `Φ : A ≃⋆ₐ[ℂ] B`. -/
theorem kirchberg_phillips_homotopy_classification_proof.{u}
    {A B : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (hA : IsKirchbergAlgebra A) (hB : IsKirchbergAlgebra B)
    {f : A →⋆ₐ[ℂ] B} (hf : IsUnitalHomotopyEquiv f) :
    ∃ Φ : A ≃⋆ₐ[ℂ] B, HomotopicStarAlgHom Φ.toStarAlgHom f := by
  have _ : SeparableSpace A := hA.1
  have _ : SeparableSpace B := hB.1
  exact exists_starAlgEquiv_homotopic_of_hasBasicHomotopyPath
    (hasBasicHomotopyPath_of_isKirchbergAlgebra hA hA)
    (hasBasicHomotopyPath_of_isKirchbergAlgebra hB hB) hf

end CStarAlgebra.Kirchberg
