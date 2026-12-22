module

public import PaperLib.Analysis.VonNeumannAlgebra.TypeInMatrix

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Type Classification Base-Case and Sharpness Witnesses

Concrete operator-algebraic witnesses (under standard Lean axioms) showing nontriviality and
sharpness of the Murray--von Neumann type predicates defined in
`PaperLib.Analysis.VonNeumannAlgebra.TypeClasses`:

* $\mathcal{B}(\mathbb{C}^n)$ ($n \ge 1$) is of Type $\mathrm{I}_n$, finite, not Type
  $\mathrm{II}_1$, and not properly infinite.
* The diagonal von Neumann algebra $\ell^\infty(\{0, 1\})$ on $\mathbb{C}^2$ is of Type
  $\mathrm{I}_1$.
* $\mathcal{B}(\ell^2(\mathbb{N}))$ is properly infinite.
* Every Type $\mathrm{II}_1$ factor in the dimension-function sense satisfies `IsTypeII1`.

## Main declarations

* `VonNeumannAlgebra.isTypeIn_top_euclideanSpace`
* `VonNeumannAlgebra.isFinite_top_euclideanSpace`
* `VonNeumannAlgebra.isTypeIn_one_diagVonNeumannAlgebra`
* `VonNeumannAlgebra.isProperlyInfinite_top_lp_nat`
* `VonNeumannAlgebra.isMinimalProjection_of_isAbelianProjection_of_isProjectionCentral`
* `VonNeumannAlgebra.isTypeII1_of_isTypeII1Factor`
* `VonNeumannAlgebra.not_isTypeII1_top_euclideanSpace`
* `VonNeumannAlgebra.not_isProperlyInfinite_top_euclideanSpace`

## References

* B V Rajarama Bhat, Soumyashant Nayak, P Shankar, *On products of symmetries in von Neumann
  algebras*, arXiv:2204.00009 (2022) (source licensed under CC BY 4.0).
-/

open scoped ComplexOrder ENNReal InnerProductSpace Matrix
open TauCeti

namespace VonNeumannAlgebra

public section

section Witnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def euclideanUnitOp {n : ℕ} (i j : Fin n) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).symm.toContinuousLinearMap ∘L
    ((LinearMap.single ℂ (fun _ : Fin n ↦ ℂ) i).comp
      (LinearMap.proj j)).toContinuousLinearMap ∘L
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)).toContinuousLinearMap

private lemma euclideanUnitOp_apply {n : ℕ} (i j : Fin n) (v : EuclideanSpace ℂ (Fin n))
    (k : Fin n) : euclideanUnitOp i j v k = if k = i then v j else 0 := by
  change Pi.single (M := fun _ : Fin n ↦ ℂ) i (v j) k = if k = i then v j else 0
  by_cases h : k = i
  · subst h; simp
  · simp [h]

private lemma euclideanUnitOp_mul {n : ℕ} (i j k l : Fin n) :
    euclideanUnitOp i j * euclideanUnitOp k l = if j = k then euclideanUnitOp i l else 0 := by
  ext v m
  change euclideanUnitOp i j (euclideanUnitOp k l v) m = _
  rw [euclideanUnitOp_apply, euclideanUnitOp_apply]
  by_cases hjk : j = k
  · subst hjk; simp [euclideanUnitOp_apply]
  · simp [hjk]

private lemma euclideanUnitOp_star {n : ℕ} (i j : Fin n) :
    star (euclideanUnitOp i j) = euclideanUnitOp j i := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff (euclideanUnitOp j i) (euclideanUnitOp i j)).mpr
    fun v w ↦ ?_).symm
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single i]
  · simp [euclideanUnitOp_apply]
  · intro m _ hm; simp [euclideanUnitOp_apply, hm]
  · intro h; exact absurd (Finset.mem_univ i) h
  · intro m _ hm; simp [euclideanUnitOp_apply, hm]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma euclideanUnitOp_sum {n : ℕ} :
    ∑ i : Fin n, euclideanUnitOp i i = (1 : EuclideanSpace ℂ (Fin n) →L[ℂ] _) := by
  ext v k
  rw [FunLike.coe_sum, Finset.sum_apply, one_apply_eq_self]
  change (∑ i : Fin n, euclideanUnitOp i i v).ofLp k = v.ofLp k
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · simp [euclideanUnitOp_apply]
  · intro i _ hi; simp [euclideanUnitOp_apply, Ne.symm hi]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- For every $n \ge 1$, the full operator algebra $\mathcal{B}(\mathbb{C}^n) = \top$ is of
Type $\mathrm{I}_n$. -/
theorem isTypeIn_top_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    IsTypeIn (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) n := by
  rw [isTypeIn_iff]
  have hn_pos : 0 < n := hn
  let i0 : Fin n := ⟨0, hn_pos⟩
  have hne : (1 : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n)))) ≠ 0 := by
    intro h
    have h1 := congrArg (fun T : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) ↦
      T.val (PiLp.single 2 i0 (1 : ℂ)) i0) h
    simp at h1
  let e : Fin n → (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) :=
    fun i ↦ ⟨euclideanUnitOp i i, mem_top⟩
  refine ⟨hn, nontrivial_iff.mpr ⟨1, 0, hne⟩, e, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [StarProjection.isAbelianProjection_iff]
    refine ⟨⟨Subtype.ext (by simpa using euclideanUnitOp_mul i i i i),
      Subtype.ext (euclideanUnitOp_star i i)⟩, fun x y ↦ Subtype.ext ?_⟩
    have hcorner : ∀ T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n),
        euclideanUnitOp i i * T * euclideanUnitOp i i =
          (T (PiLp.single 2 i 1) i) • euclideanUnitOp i i := fun T ↦ by
      ext v k
      change euclideanUnitOp i i (T (euclideanUnitOp i i v)) k =
        (T (PiLp.single 2 i 1) i) * euclideanUnitOp i i v k
      rw [euclideanUnitOp_apply, euclideanUnitOp_apply]
      have hvec : euclideanUnitOp i i v = (v i) • PiLp.single 2 i (1 : ℂ) := by
        ext m; rw [euclideanUnitOp_apply]; by_cases hm : m = i
        · subst hm; simp
        · simp [hm]
      by_cases hk : k = i
      · subst hk; simp [hvec, mul_comm]
      · simp [hk]
    change (euclideanUnitOp i i * x.val * euclideanUnitOp i i) *
        (euclideanUnitOp i i * y.val * euclideanUnitOp i i) =
      (euclideanUnitOp i i * y.val * euclideanUnitOp i i) *
        (euclideanUnitOp i i * x.val * euclideanUnitOp i i)
    rw [hcorner x.val, hcorner y.val, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm]
  · intro i j hij
    exact Subtype.ext (by simpa [hij] using euclideanUnitOp_mul i i j j)
  · intro i j
    rw [StarProjection.murrayVonNeumannEquiv_iff]
    refine ⟨⟨euclideanUnitOp j i, mem_top⟩, Subtype.ext ?_, Subtype.ext ?_⟩
    · change star (euclideanUnitOp j i) * euclideanUnitOp j i = euclideanUnitOp i i
      rw [euclideanUnitOp_star]; simpa using euclideanUnitOp_mul i j j i
    · change euclideanUnitOp j i * star (euclideanUnitOp j i) = euclideanUnitOp j j
      rw [euclideanUnitOp_star]; simpa using euclideanUnitOp_mul j i i j
  · exact Subtype.ext <| by
      change ((⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))).toStarSubalgebra.subtype
        (∑ i : Fin n, e i)) = 1
      rw [map_sum (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))).toStarSubalgebra.subtype
        e Finset.univ]
      exact euclideanUnitOp_sum

/-- For every $n \in \mathbb{N}$, $\mathcal{B}(\mathbb{C}^n) = \top$ is finite. -/
theorem isFinite_top_euclideanSpace (n : ℕ) :
    (PaperLib.Analysis.VonNeumannAlgebra.IsFinite
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ
      (Fin n)))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [isFinite_iff, StarProjection.isFiniteProjection_iff]
    refine ⟨.one _, fun q _ _ _ ↦ Subtype.ext ?_⟩
    ext v i; exact Fin.elim0 i
  · exact (isTypeIn_top_euclideanSpace hn).isFinite

/-- The diagonal von Neumann algebra $\ell^\infty(\{0,1\})$ on $\mathbb{C}^2$ is of
Type $\mathrm{I}_1$. -/
theorem isTypeIn_one_diagVonNeumannAlgebra : IsTypeIn diagVonNeumannAlgebra 1 := by
  rw [isTypeIn_iff]
  have hne : (1 : diagVonNeumannAlgebra) ≠ 0 := by
    intro h
    have h1 := congrArg (fun T : diagVonNeumannAlgebra ↦
      T.val (PiLp.single 2 (0 : Fin 2) (1 : ℂ)) 0) h
    simp at h1
  refine ⟨le_rfl, nontrivial_iff.mpr ⟨1, 0, hne⟩, fun _ ↦ 1, ?_, ?_, ?_, ?_⟩
  · intro _
    rw [StarProjection.isAbelianProjection_iff]
    refine ⟨.one _, fun x y ↦ Subtype.ext ?_⟩
    simpa using mul_comm_of_mem_diagVonNeumannAlgebra x.property y.property
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · intro _ _
    exact StarProjection.murrayVonNeumannEquiv_refl (.one _)
  · simp

/-- The full operator algebra $\mathcal{B}(\ell^2(\mathbb{N})) = \top$ is properly infinite. -/
theorem isProperlyInfinite_top_lp_nat :
    (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2)).IsProperlyInfinite := by
  have h1_inf : StarProjection.IsInfiniteProjection
      (1 : (⊤ : VonNeumannAlgebra (lp (fun _ : ℕ ↦ ℂ) 2))) := by
    rw [StarProjection.isInfiniteProjection_iff_exists]
    obtain ⟨_, q, hq, hq1, heq, hne⟩ := StarProjection.isInfiniteProjection_iff_exists.mp
      ContinuousLinearMap.isInfiniteProjection_one_lp_two
    refine ⟨.one _, ⟨q, mem_top⟩,
      ⟨Subtype.ext hq.isIdempotentElem.eq, Subtype.ext hq.isSelfAdjoint.star_eq⟩,
      by rw [StarProjection.projLe_iff, mul_one], ?_, fun h ↦ hne (congrArg Subtype.val h)⟩
    obtain ⟨v, hv1, hv2⟩ := StarProjection.murrayVonNeumannEquiv_iff.mp heq
    exact StarProjection.murrayVonNeumannEquiv_iff.mpr
      ⟨⟨v, mem_top⟩, Subtype.ext hv1, Subtype.ext hv2⟩
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) :=
    ⟨⟨lp.single 2 (0 : ℕ) (1 : ℂ), 0, fun h ↦ by
      have := congrArg (fun x : lp (fun _ : ℕ ↦ ℂ) 2 ↦ x 0) h; simp at this⟩⟩
  have hcent := ContinuousLinearMap.isProjectionCentral (H := lp (fun _ : ℕ ↦ ℂ) 2)
  rw [isProperlyInfinite_iff]
  refine ⟨nontrivial_iff.mpr ⟨1, 0, fun h ↦ hcent.one_ne_zero (congrArg Subtype.val h)⟩,
    fun z hz hz0 ↦ ?_⟩
  have hz_cent : StarProjection.IsCentralStarProjection (z : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] _) :=
    ⟨isStarProjection_coe hz.isStarProjection,
      fun x ↦ congrArg Subtype.val (hz.mul_comm ⟨x, mem_top⟩)⟩
  rcases hcent.eq_zero_or_eq_one hz_cent with h0 | h1
  · exact absurd (Subtype.ext h0) hz0
  · have hz1 : z = 1 := Subtype.ext h1
    rw [hz1]; exact h1_inf

/-- In a projection-central concrete von Neumann algebra, every nonzero abelian projection is
minimal. -/
theorem isMinimalProjection_of_isAbelianProjection_of_isProjectionCentral
    {M : VonNeumannAlgebra H} (hM : StarProjection.IsProjectionCentral M)
    {p : M} (hp : StarProjection.IsAbelianProjection p) (hp0 : p ≠ 0) :
    StarProjection.IsMinimalProjection p := by
  rw [StarProjection.isMinimalProjection_iff]
  refine ⟨hp0, hp.isStarProjection, fun q hq hqp ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hq0, hqp_ne⟩ := hnot
  let r : M := p - q
  have hr : IsStarProjection r := hqp.isStarProjection_sub hq hp.isStarProjection
  have hr0 : r ≠ 0 := fun h ↦ hqp_ne (sub_eq_zero.mp h).symm
  have hqr : q * r = 0 := hqp.mul_sub hq
  have hrp : StarProjection.ProjLe r p := by
    rw [StarProjection.projLe_iff]
    change (p - q) * p = p - q
    rw [sub_mul, hp.isStarProjection.isIdempotentElem.eq, StarProjection.projLe_iff.mp hqp]
  have hsub_contradict : ∀ {x₁ x₂ : M}, IsStarProjection x₁ → IsStarProjection x₂ →
      StarProjection.ProjLe x₁ p → StarProjection.ProjLe x₂ p → x₁ * x₂ = 0 →
      StarProjection.MurrayVonNeumannSubequiv x₁ x₂ → x₁ = 0 :=
      fun {x₁ x₂} hx₁ hx₂ hx₁p hx₂p hx₁₂ hsub ↦ by
    let s : M := hsub.subproj
    have hs : IsStarProjection s := hsub.isStarProjection_subproj
    have hsb : StarProjection.ProjLe s x₂ := hsub.projLe_subproj
    have heq : StarProjection.MurrayVonNeumannEquiv x₁ s := hsub.murrayVonNeumannEquiv_subproj
    let v : M := heq.normalizedWitness
    have hsp : StarProjection.ProjLe s p := hsb.trans hx₂p
    have hpv : p * v = v := by
      have hsv : s * v = v := heq.left_mul_normalizedWitness hs
      rw [← hsv, ← mul_assoc, hsp.mul_eq_right hs hp.isStarProjection]
    have hvp : v * p = v := by
      have hva : v * x₁ = v := heq.normalizedWitness_mul_right hx₁
      rw [← hva, mul_assoc, StarProjection.projLe_iff.mp hx₁p]
    have hpvp : p * v * p = v := by rw [hpv, hvp]
    have hpvs : p * star v * p = star v := by
      have h := congrArg star hpvp
      simpa [star_mul, hp.isStarProjection.isSelfAdjoint.star_eq, mul_assoc] using h
    have has : x₁ = s := by
      calc x₁ = star v * v := (heq.star_normalizedWitness_mul_self hx₁ hs).symm
        _ = (p * star v * p) * (p * v * p) := by rw [hpvs, hpvp]
        _ = (p * v * p) * (p * star v * p) := hp.corner_mul_comm (star v) v
        _ = v * star v := by rw [hpvs, hpvp]
        _ = s := heq.normalizedWitness_mul_star_self hx₁ hs
    calc x₁ = x₁ * x₁ := hx₁.isIdempotentElem.eq.symm
      _ = x₁ * s := by rw [← has]
      _ = x₁ * (x₂ * s) := by rw [hsb.mul_eq_right hs hx₂]
      _ = (x₁ * x₂) * s := by rw [mul_assoc]
      _ = 0 := by rw [hx₁₂, zero_mul]
  rcases murrayVonNeumannSubequiv_or_of_isProjectionCentral hM hq hr with h1 | h2
  · exact hq0 (hsub_contradict hq hr hqp hrp hqr h1)
  · exact hr0 (hsub_contradict hr hq hrp hqp
      (StarProjection.mul_eq_zero_symm_of_isStarProjection hq hr hqr) h2)

/-- Every concrete Type $\mathrm{II}_1$ factor (in the dimension-function sense
`StarProjection.IsTypeII1Factor`) is a Type $\mathrm{II}_1$ von Neumann algebra in the sense of
`VonNeumannAlgebra.IsTypeII1`. -/
theorem isTypeII1_of_isTypeII1Factor {M : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) : M.IsTypeII1 := by
  obtain ⟨hcent, hdiff, hD, _⟩ := StarProjection.isTypeII1Factor_iff.mp hT
  rw [isTypeII1_iff]
  refine ⟨nontrivial_iff.mpr ⟨1, 0, hcent.one_ne_zero⟩, ?_, fun p hp ↦ ?_⟩
  · rw [isFinite_iff]
    exact hD.isFiniteProjection_of_lt_top (.one M)
      (by rw [hT.apply_one_eq_one]; exact ENNReal.one_lt_top)
  · by_contra hp0
    exact (StarProjection.isDiffuse_iff.mp hdiff) p
      (isMinimalProjection_of_isAbelianProjection_of_isProjectionCentral hcent hp hp0)

/-- Sharpness witness: $\mathcal{B}(\mathbb{C}^n)$ ($n \ge 1$) is not Type $\mathrm{II}_1$. -/
theorem not_isTypeII1_top_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    ¬ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))).IsTypeII1 := by
  intro hII1
  obtain ⟨_, hnt, e, hab, _, _, hsum⟩ := isTypeIn_iff.mp (isTypeIn_top_euclideanSpace hn)
  have hall0 : ∀ i : Fin n, e i = 0 := fun i ↦ hII1.eq_zero_of_isAbelianProjection (hab i)
  have h01 : (0 : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n)))) = 1 := by
    rw [← hsum]; simp [hall0]
  have _ := hnt
  exact zero_ne_one h01

/-- Sharpness witness: $\mathcal{B}(\mathbb{C}^n)$ is not properly infinite. -/
theorem not_isProperlyInfinite_top_euclideanSpace (n : ℕ) :
    ¬ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))).IsProperlyInfinite :=
  fun h ↦ h.not_isFinite (isFinite_top_euclideanSpace n)

end Witnesses

end

end VonNeumannAlgebra
