module

public import PaperLib.Dynamics.LinearDynamics.Cyclicity
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Hilbert Conjugations and Complex Symmetric Operators

This module develops the theory of Hilbert-space conjugations (antiunitary involutions) and complex
symmetric bounded operators on complex Hilbert spaces, following Garcia--Putinar, proved under
standard Lean axioms.

## Main declarations

- `HilbertConjugation`: a conjugate-linear isometric involution $J : H \simeq_{\mathrm{li}}^\star H$
  on a complex inner product space, equipped with `FunLike`, `@[ext]`, `toLinearIsometryEquiv`,
  `involutive`, `symm_eq_self`, `inner_map_map`, `inner_map_left`, `inner_map_right`, and
  `HilbertConjugation.conjUnitary`.
- `HilbertConjugation.ofHilbertBasis`: canonical coordinatewise conjugation induced by any
  `HilbertBasis ι ℂ H`, fixing every basis vector.
- `HilbertConjugation.exists_hilbertBasis_fixed`: every Hilbert conjugation on a complete complex
  Hilbert space admits an orthonormal Hilbert basis of $J$-fixed vectors (Garcia--Putinar).
- `HilbertConjugation.IsSymmetric`, `HilbertConjugation.IsComplexSymmetric`: $J$-symmetry
  ($J T = T^\dagger J$) and complex symmetry ($\exists J,\, J T = T^\dagger J$), with `_def`,
  `@[simp, grind =]` `_iff`, `HilbertConjugation.isSymmetric_iff_comp_eq`,
  `HilbertConjugation.isSymmetric_iff_conj_eq_adjoint`, and
  `HilbertConjugation.isSymmetric_iff_inner_eq`.
- `HilbertConjugation.isSymmetric_iff_inner_basis_symm`,
  `HilbertConjugation.isComplexSymmetric_iff_exists_hilbertBasis_symm`,
  `HilbertConjugation.IsComplexSymmetric.of_hilbertBasis_symm`: Garcia--Putinar equivalence with
  admitting a symmetric matrix representation in an orthonormal Hilbert basis.
- Permanence and transfer: `HilbertConjugation.IsSymmetric.{adjoint, zero, one, add, neg, sub,
  smul, pow, conj_unitary}`, `HilbertConjugation.IsComplexSymmetric.{adjoint, conj_unitary}`,
  `HilbertConjugation.IsSymmetric.ker_eq_map_ker_adjoint`,
  `HilbertConjugation.IsSymmetric.injective_iff_adjoint_injective`,
  `HilbertConjugation.IsComplexSymmetric.injective_iff_adjoint_injective`,
  `HilbertConjugation.IsSymmetric.denseRange_iff_adjoint_denseRange`,
  `HilbertConjugation.IsComplexSymmetric.denseRange_iff_adjoint_denseRange`.
- Linear-dynamics transfer: `HilbertConjugation.IsSymmetric.isCyclicVector_map_iff`,
  `HilbertConjugation.IsSymmetric.isCyclic_iff_adjoint`,
  `HilbertConjugation.IsComplexSymmetric.isCyclic_iff_adjoint`,
  `HilbertConjugation.IsSymmetric.isSupercyclicVector_map_iff`,
  `HilbertConjugation.IsSymmetric.isSupercyclic_iff_adjoint`,
  `HilbertConjugation.IsComplexSymmetric.isSupercyclic_iff_adjoint`.
- Separating witnesses: `HilbertConjugation.complexConj`,
  `HilbertConjugation.isComplexSymmetric_complex_mul`,
  `HilbertConjugation.unilateralRightShift`, and
  `HilbertConjugation.not_isComplexSymmetric_unilateralShift`.

## References

* Pham Viet Hai, Waleed Noor, Osmar Reis Severiano, *Cyclicity of composition operators on the
  Paley-Wiener spaces*, arXiv:2411.01339 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace ComplexConjugate ENNReal

/-- A Hilbert conjugation on a complex inner product space $H$ is a conjugate-linear isometric
involution $J : H \simeq_{\mathrm{li}}^\star H$. -/
structure HilbertConjugation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The underlying conjugate-linear isometric equivalence. -/
  toLinearIsometryEquiv : H ≃ₗᵢ⋆[ℂ] H
  /-- Involutivity: $J(J(x)) = x$ for all $x \in H$. -/
  involutive' : Function.Involutive toLinearIsometryEquiv

namespace HilbertConjugation

section Basic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Coercion of a `HilbertConjugation` to its underlying function. -/
instance instFunLike : FunLike (HilbertConjugation H) H H where
  coe J := J.toLinearIsometryEquiv
  coe_injective J₁ J₂ h := by
    cases J₁
    cases J₂
    congr
    exact DFunLike.coe_injective h

lemma coe_def (J : HilbertConjugation H) : (J : H → H) = J.toLinearIsometryEquiv := rfl

@[ext]
theorem ext {J₁ J₂ : HilbertConjugation H} (h : ∀ x, J₁ x = J₂ x) : J₁ = J₂ :=
  DFunLike.ext J₁ J₂ h

@[simp, grind =]
lemma toLinearIsometryEquiv_apply (J : HilbertConjugation H) (x : H) :
    J.toLinearIsometryEquiv x = J x := rfl

@[simp, grind =]
lemma involutive (J : HilbertConjugation H) (x : H) : J (J x) = x := J.involutive' x

/-- The inverse of a Hilbert conjugation equals itself. -/
@[simp, grind =]
theorem symm_eq_self (J : HilbertConjugation H) :
    J.toLinearIsometryEquiv.symm = J.toLinearIsometryEquiv := by
  ext x; exact J.toLinearIsometryEquiv.injective (by simp)

@[simp, grind =]
lemma map_add (J : HilbertConjugation H) (x y : H) : J (x + y) = J x + J y :=
  J.toLinearIsometryEquiv.map_add x y

@[simp, grind =]
lemma map_sub (J : HilbertConjugation H) (x y : H) : J (x - y) = J x - J y :=
  J.toLinearIsometryEquiv.map_sub x y

@[simp, grind =]
lemma map_neg (J : HilbertConjugation H) (x : H) : J (-x) = -J x :=
  J.toLinearIsometryEquiv.map_neg x

@[simp, grind =]
lemma map_smul (J : HilbertConjugation H) (c : ℂ) (x : H) : J (c • x) = conj c • J x :=
  J.toLinearIsometryEquiv.map_smulₛₗ c x

@[simp, grind =]
lemma map_zero (J : HilbertConjugation H) : J 0 = 0 := J.toLinearIsometryEquiv.map_zero

@[simp, grind =]
lemma norm_map (J : HilbertConjugation H) (x : H) : ‖J x‖ = ‖x‖ :=
  J.toLinearIsometryEquiv.norm_map x

/-- A Hilbert conjugation is antiunitary: $\langle J x, J y \rangle = \langle y, x \rangle$. -/
@[simp, grind =]
theorem inner_map_map (J : HilbertConjugation H) (x y : H) : ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have hre : RCLike.re ⟪J x, J y⟫_ℂ = RCLike.re ⟪y, x⟫_ℂ := by
    rw [re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,
      re_inner_eq_norm_add_mul_self_sub_norm_sub_mul_self_div_four,
      ← J.map_add, ← J.map_sub, J.norm_map, J.norm_map, add_comm y x, norm_sub_rev y x]
  have him : RCLike.im ⟪J x, J y⟫_ℂ = RCLike.im ⟪y, x⟫_ℂ := by
    rw [im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four,
      im_inner_eq_norm_sub_i_smul_mul_self_sub_norm_add_i_smul_mul_self_div_four]
    have hI : (RCLike.I : ℂ) = Complex.I := rfl
    rw [hI]
    have h1 : ‖J x - Complex.I • J y‖ = ‖y - Complex.I • x‖ := by
      have hsub : J x - Complex.I • J y = J (x + Complex.I • y) := by
        rw [J.map_add, J.map_smul, Complex.conj_I, neg_smul, sub_eq_add_neg]
      rw [hsub, J.norm_map]
      have hmul : ‖(-Complex.I) • (x + Complex.I • y)‖ = ‖x + Complex.I • y‖ := by
        rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      rw [← hmul, smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
        add_comm, neg_smul, ← sub_eq_add_neg]
    have h2 : ‖J x + Complex.I • J y‖ = ‖y + Complex.I • x‖ := by
      have hadd : J x + Complex.I • J y = J (x - Complex.I • y) := by
        rw [J.map_sub, J.map_smul, Complex.conj_I, neg_smul, sub_neg_eq_add]
      rw [hadd, J.norm_map]
      have hmul : ‖Complex.I • (x - Complex.I • y)‖ = ‖x - Complex.I • y‖ := by
        rw [norm_smul, Complex.norm_I, one_mul]
      rw [← hmul, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
    rw [h1, h2]
  exact Complex.ext hre him

theorem bijective (J : HilbertConjugation H) : Function.Bijective J :=
  J.toLinearIsometryEquiv.bijective

theorem injective (J : HilbertConjugation H) : Function.Injective J :=
  J.toLinearIsometryEquiv.injective

theorem surjective (J : HilbertConjugation H) : Function.Surjective J :=
  J.toLinearIsometryEquiv.surjective

theorem continuous (J : HilbertConjugation H) : Continuous J :=
  J.toLinearIsometryEquiv.continuous

theorem inner_map_left (J : HilbertConjugation H) (x y : H) : ⟪J x, y⟫_ℂ = ⟪J y, x⟫_ℂ := by
  simpa only [J.involutive] using J.inner_map_map x (J y)

theorem inner_map_right (J : HilbertConjugation H) (x y : H) : ⟪x, J y⟫_ℂ = ⟪y, J x⟫_ℂ := by
  simpa only [J.involutive] using J.inner_map_map (J x) y

/-- Transport of a Hilbert conjugation along a unitary equivalence $U : H \simeq_{\mathrm{li}} K$,
given by $U \circ J \circ U^{-1}$. -/
def conjUnitary {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (J : HilbertConjugation H) (U : H ≃ₗᵢ[ℂ] K) : HilbertConjugation K where
  toLinearIsometryEquiv := (U.symm.trans J.toLinearIsometryEquiv).trans U
  involutive' y := by
    change U (J (U.symm (U (J (U.symm y))))) = y
    rw [U.symm_apply_apply, J.involutive, U.apply_symm_apply]

lemma conjUnitary_def {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (J : HilbertConjugation H) (U : H ≃ₗᵢ[ℂ] K) :
    (J.conjUnitary U).toLinearIsometryEquiv = (U.symm.trans J.toLinearIsometryEquiv).trans U :=
  rfl

@[simp, grind =]
lemma conjUnitary_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (J : HilbertConjugation H) (U : H ≃ₗᵢ[ℂ] K) (y : K) :
    J.conjUnitary U y = U (J (U.symm y)) := rfl

end Basic

section BasisConjugation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Coordinatewise complex conjugation on $\ell^2(\iota, \mathbb{C})$ as a Hilbert conjugation. -/
noncomputable def lpTwoConj (ι : Type*) : HilbertConjugation (lp (fun _ : ι ↦ ℂ) 2) :=
  let toFun : lp (fun _ : ι ↦ ℂ) 2 → lp (fun _ : ι ↦ ℂ) 2 := fun x ↦
    ⟨fun i ↦ conj (x i), by
      change Memℓp (fun i ↦ conj (x i)) 2
      have hx : Memℓp (fun i ↦ (x i : ℂ)) 2 := x.memℓp
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hx ⊢
      simpa only [RCLike.norm_conj] using hx⟩
  let lin : lp (fun _ : ι ↦ ℂ) 2 →ₗ⋆[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
    { toFun := toFun
      map_add' := fun x y ↦ by ext i; exact _root_.map_add (starRingEnd ℂ) (x i) (y i)
      map_smul' := fun c x ↦ by ext i; simp [toFun] }
  have hinv : Function.Involutive lin := fun x ↦ by ext i; simp [lin, toFun]
  { toLinearIsometryEquiv :=
      { LinearEquiv.ofInvolutive lin hinv with
        norm_map' := fun x ↦ by
          rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
            lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
          congr 1; congr 1; ext i; simp [lin, toFun] }
    involutive' := hinv }

@[simp, grind =]
lemma lpTwoConj_apply {ι : Type*} (x : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    lpTwoConj ι x i = conj (x i) := rfl

/-- The canonical Hilbert conjugation associated to an orthonormal Hilbert basis $b$, acting by
complex conjugation of coordinates in $b$. -/
noncomputable def ofHilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H) : HilbertConjugation H :=
  (lpTwoConj ι).conjUnitary b.repr.symm

lemma ofHilbertBasis_def {ι : Type*} (b : HilbertBasis ι ℂ H) :
    ofHilbertBasis b = (lpTwoConj ι).conjUnitary b.repr.symm := rfl

@[simp, grind =]
theorem ofHilbertBasis_repr {ι : Type*} (b : HilbertBasis ι ℂ H) (x : H) (i : ι) :
    b.repr (ofHilbertBasis b x) i = conj (b.repr x i) := by
  change b.repr (b.repr.symm (lpTwoConj ι (b.repr x))) i = conj (b.repr x i)
  rw [b.repr.apply_symm_apply, lpTwoConj_apply]

@[simp, grind =]
theorem ofHilbertBasis_apply_basis {ι : Type*} (b : HilbertBasis ι ℂ H) (i : ι) :
    ofHilbertBasis b (b i) = b i := by
  classical
  apply b.repr.injective
  ext j
  rw [ofHilbertBasis_repr]
  have hself : b.repr (b i) = lp.single 2 i (1 : ℂ) := b.repr_self i
  rw [hself]
  by_cases h : j = i
  · subst h; simp [lp.single_apply]
  · simp [lp.single_apply, h]

/-- Every Hilbert conjugation $J$ on a complete complex Hilbert space $H$ admits an orthonormal
Hilbert basis consisting of $J$-fixed vectors (Garcia--Putinar). -/
theorem exists_hilbertBasis_fixed [CompleteSpace H] (J : HilbertConjugation H) :
    ∃ (S : Set H) (b : HilbertBasis S ℂ H), ⇑b = ((↑) : S → H) ∧ ∀ i : S, J (b i) = b i := by
  let P : Set (Set H) :=
    {S | Orthonormal ℂ ((↑) : S → H) ∧ ∀ x ∈ S, J x = x}
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · exact orthonormal_sUnion_of_directed hch.directedOn fun s hs ↦ (hc hs).1
    · rintro x ⟨s, hs, hxs⟩
      exact (hc hs).2 x hxs
  obtain ⟨S, hS_mem, hS_max⟩ := zorn_subset P hchain
  have hS_orth : Orthonormal ℂ ((↑) : S → H) := hS_mem.1
  have hS_fix : ∀ x ∈ S, J x = x := hS_mem.2
  have hbot : (Submodule.span ℂ (Set.range ((↑) : S → H)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hy_orth : ∀ s ∈ S, ⟪s, y⟫_ℂ = 0 := by
      intro s hs
      exact (Submodule.mem_orthogonal _ y).mp hy s (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩)
    have hJy_orth : ∀ s ∈ S, ⟪s, J y⟫_ℂ = 0 := by
      intro s hs
      rw [← hS_fix s hs, J.inner_map_map, inner_eq_zero_symm]
      exact hy_orth s hs
    have hfixed_zero : ∀ w : H, J w = w → (∀ s ∈ S, ⟪s, w⟫_ℂ = 0) → w = 0 := by
      intro w hw_fix hw_orth
      by_contra hw_ne
      let u : H := (‖w‖⁻¹ : ℂ) • w
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
      have hu_fix : J u = u := by
        simp only [u, J.map_smul, map_inv₀, Complex.conj_ofReal, hw_fix]
      have hu_orth : ∀ s ∈ S, ⟪s, u⟫_ℂ = 0 := by
        intro s hs
        simp only [u, inner_smul_right, hw_orth s hs, mul_zero]
      have hu_not_mem : u ∉ S := by
        intro huS
        have h0 := hu_orth u huS
        rw [inner_self_eq_zero] at h0
        have := norm_eq_zero.mpr h0
        rw [hu_norm] at this
        norm_num at this
      have hins_orth : Orthonormal ℂ (Subtype.val : ↥(insert u S) → H) := by
        refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
        · rcases Set.mem_insert_iff.mp a.property with ha | haS
          · simpa only [ha] using hu_norm
          · exact hS_orth.1 ⟨a.val, haS⟩
        · have hne : a.val ≠ b.val := fun h ↦ hab (Subtype.ext h)
          dsimp only
          rcases Set.mem_insert_iff.mp a.property with ha | haS <;>
            rcases Set.mem_insert_iff.mp b.property with hb | hbS
          · exact False.elim (hne (ha.trans hb.symm))
          · rw [ha, inner_eq_zero_symm]; exact hu_orth b.val hbS
          · rw [hb]; exact hu_orth a.val haS
          · exact hS_orth.2 (show (⟨a.val, haS⟩ : S) ≠ ⟨b.val, hbS⟩ from fun h ↦
              hne (congrArg (Subtype.val : S → H) h))
      have hins_mem : insert u S ∈ P := by
        refine ⟨hins_orth, ?_⟩
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hzS
        · exact hu_fix
        · exact hS_fix z hzS
      have hsub := hS_max hins_mem (Set.subset_insert u S)
      exact hu_not_mem (hsub (Set.mem_insert u S))
    have hu0 : y + J y = 0 := by
      refine hfixed_zero (y + J y) ?_ ?_
      · rw [J.map_add, J.involutive, add_comm]
      · intro s hs
        rw [inner_add_right, hy_orth s hs, hJy_orth s hs, add_zero]
    have hv0 : Complex.I • (y - J y) = 0 := by
      refine hfixed_zero (Complex.I • (y - J y)) ?_ ?_
      · rw [J.map_smul, Complex.conj_I, J.map_sub, J.involutive, neg_smul, ← smul_neg, neg_sub]
      · intro s hs
        rw [inner_smul_right, inner_sub_right, hy_orth s hs, hJy_orth s hs, sub_zero, mul_zero]
    have hsub0 : y - J y = 0 := by
      have := congrArg (fun z : H ↦ (-Complex.I) • z) hv0
      simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, smul_zero] using this
    have htwo : (2 : ℂ) • y = 0 := by
      calc (2 : ℂ) • y = (y + J y) + (y - J y) := by
            rw [two_smul]; abel
        _ = 0 := by rw [hu0, hsub0, add_zero]
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  let b : HilbertBasis S ℂ H := HilbertBasis.mkOfOrthogonalEqBot hS_orth hbot
  refine ⟨S, b, HilbertBasis.coe_mkOfOrthogonalEqBot hS_orth hbot, fun i ↦ ?_⟩
  rw [show b i = (i : H) from congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hS_orth hbot) i]
  exact hS_fix i.val i.property

/-- Complex conjugation on $\mathbb{C}$ as a Hilbert conjugation. -/
def complexConj : HilbertConjugation ℂ where
  toLinearIsometryEquiv :=
    { toFun := conj
      invFun := conj
      left_inv := fun z ↦ by simp
      right_inv := fun z ↦ by simp
      map_add' := _root_.map_add (starRingEnd ℂ)
      map_smul' := fun c x ↦ by simp
      norm_map' := fun z ↦ by simp }
  involutive' z := by simp

lemma complexConj_def : (complexConj : ℂ → ℂ) = conj := rfl

@[simp, grind =]
lemma complexConj_apply (z : ℂ) : complexConj z = conj z := rfl

end BasisConjugation

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded operator $T \in \mathcal{B}(H)$ is $J$-symmetric with respect to a Hilbert
conjugation $J$ if $J(T x) = T^\dagger (J x)$ for all $x \in H$. -/
def IsSymmetric (J : HilbertConjugation H) (T : H →L[ℂ] H) : Prop :=
  ∀ x : H, J (T x) = (T†) (J x)

lemma isSymmetric_def (J : HilbertConjugation H) (T : H →L[ℂ] H) :
    J.IsSymmetric T = ∀ x : H, J (T x) = (T†) (J x) := rfl

@[simp, grind =]
lemma isSymmetric_iff {J : HilbertConjugation H} {T : H →L[ℂ] H} :
    J.IsSymmetric T ↔ ∀ x : H, J (T x) = (T†) (J x) := Iff.rfl

/-- A bounded operator $T \in \mathcal{B}(H)$ is complex symmetric if there exists a Hilbert
conjugation $J$ on $H$ for which $T$ is $J$-symmetric. -/
def IsComplexSymmetric (T : H →L[ℂ] H) : Prop :=
  ∃ J : HilbertConjugation H, J.IsSymmetric T

lemma isComplexSymmetric_def (T : H →L[ℂ] H) :
    IsComplexSymmetric T = ∃ J : HilbertConjugation H, J.IsSymmetric T := rfl

@[simp, grind =]
lemma isComplexSymmetric_iff {T : H →L[ℂ] H} :
    IsComplexSymmetric T ↔ ∃ J : HilbertConjugation H, J.IsSymmetric T := Iff.rfl

/-- $T$ is $J$-symmetric iff $J \circ T = T^\dagger \circ J$ as continuous conjugate-linear
maps. -/
theorem isSymmetric_iff_comp_eq {J : HilbertConjugation H} {T : H →L[ℂ] H} :
    J.IsSymmetric T ↔
      J.toLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp T =
        (T†).comp J.toLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap := by
  constructor
  · intro h
    ext x
    exact h x
  · intro h x
    exact DFunLike.congr_fun h x

/-- $T$ is $J$-symmetric iff $J T J = T^\dagger$ pointwise. -/
theorem isSymmetric_iff_conj_eq_adjoint {J : HilbertConjugation H} {T : H →L[ℂ] H} :
    J.IsSymmetric T ↔ ∀ x : H, J (T (J x)) = (T†) x := by
  constructor
  · intro h x
    simpa only [J.involutive] using h (J x)
  · intro h x
    simpa only [J.involutive] using h (J x)

/-- $T$ is $J$-symmetric iff $\langle T x, J y \rangle = \langle T y, J x \rangle$ for all
$x, y \in H$. -/
theorem isSymmetric_iff_inner_eq {J : HilbertConjugation H} {T : H →L[ℂ] H} :
    J.IsSymmetric T ↔ ∀ x y : H, ⟪T x, J y⟫_ℂ = ⟪T y, J x⟫_ℂ := by
  constructor
  · intro h x y
    calc ⟪T x, J y⟫_ℂ = ⟪y, J (T x)⟫_ℂ := J.inner_map_right (T x) y
      _ = ⟪y, (T†) (J x)⟫_ℂ := by rw [h x]
      _ = ⟪T y, J x⟫_ℂ := ContinuousLinearMap.adjoint_inner_right T y (J x)
  · intro h x
    refine ext_inner_left ℂ fun y ↦ ?_
    calc ⟪y, J (T x)⟫_ℂ = ⟪T x, J y⟫_ℂ := (J.inner_map_right (T x) y).symm
      _ = ⟪T y, J x⟫_ℂ := h x y
      _ = ⟪y, (T†) (J x)⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right T y (J x)).symm

end Definitions

section GarciaPutinar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Given a $J$-fixed orthonormal Hilbert basis $b$, an operator $T$ is $J$-symmetric if and only
if its matrix entries $\langle b_i, T b_j \rangle$ are symmetric in $i$ and $j$. -/
theorem isSymmetric_iff_inner_basis_symm {ι : Type*} {J : HilbertConjugation H}
    (b : HilbertBasis ι ℂ H) (hb : ∀ i : ι, J (b i) = b i) {T : H →L[ℂ] H} :
    J.IsSymmetric T ↔ ∀ i j : ι, ⟪b i, T (b j)⟫_ℂ = ⟪b j, T (b i)⟫_ℂ := by
  constructor
  · intro h i j
    have hinner := isSymmetric_iff_inner_eq.mp h (b j) (b i)
    rw [hb i, hb j] at hinner
    calc ⟪b i, T (b j)⟫_ℂ = conj ⟪T (b j), b i⟫_ℂ := (inner_conj_symm _ _).symm
      _ = conj ⟪T (b i), b j⟫_ℂ := by rw [hinner]
      _ = ⟪b j, T (b i)⟫_ℂ := inner_conj_symm _ _
  · intro hsymm
    rw [isSymmetric_iff]
    have hbasis : ∀ i : ι, J (T (b i)) = (T†) (J (b i)) := by
      intro i
      apply b.repr.injective
      ext j
      rw [b.repr_apply_apply, b.repr_apply_apply, hb i, ContinuousLinearMap.adjoint_inner_right]
      calc ⟪b j, J (T (b i))⟫_ℂ = ⟪J (b j), J (T (b i))⟫_ℂ := by rw [hb j]
        _ = ⟪T (b i), b j⟫_ℂ := J.inner_map_map (b j) (T (b i))
        _ = conj ⟪b j, T (b i)⟫_ℂ := (inner_conj_symm _ _).symm
        _ = conj ⟪b i, T (b j)⟫_ℂ := by rw [hsymm i j]
        _ = ⟪T (b j), b i⟫_ℂ := inner_conj_symm _ _
    intro x
    have hmap : Continuous (fun z : H ↦ J (T z) - (T†) (J z)) :=
      (J.continuous.comp T.continuous).sub ((T†).continuous.comp J.continuous)
    have hzero_on_span :
        (Submodule.span ℂ (Set.range b) : Set H) ⊆
          (fun z : H ↦ J (T z) - (T†) (J z)) ⁻¹' {0} := by
      intro z hz
      refine Submodule.span_induction
        (p := fun w _ ↦ J (T w) - (T†) (J w) = 0) ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨i, rfl⟩
        exact sub_eq_zero.mpr (hbasis i)
      · simp
      · intro u v _ _ hu hv
        rw [_root_.map_add, J.map_add, J.map_add, _root_.map_add]
        have hu' := sub_eq_zero.mp hu
        have hv' := sub_eq_zero.mp hv
        rw [hu', hv', sub_self]
      · intro c u _ hu
        rw [_root_.map_smul, J.map_smul, J.map_smul, _root_.map_smul]
        have hu' := sub_eq_zero.mp hu
        rw [hu', sub_self]
    have hclosed : IsClosed ((fun z : H ↦ J (T z) - (T†) (J z)) ⁻¹' {0}) :=
      isClosed_singleton.preimage hmap
    have hdense : Dense (Submodule.span ℂ (Set.range b) : Set H) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
    exact sub_eq_zero.mp (closure_minimal hzero_on_span hclosed (hdense x))

/-- If an operator $T$ has a symmetric matrix representation with respect to some orthonormal
Hilbert basis $b$, then $T$ is complex symmetric. -/
theorem IsComplexSymmetric.of_hilbertBasis_symm {ι : Type*} (b : HilbertBasis ι ℂ H)
    {T : H →L[ℂ] H} (hsymm : ∀ i j : ι, ⟪b i, T (b j)⟫_ℂ = ⟪b j, T (b i)⟫_ℂ) :
    IsComplexSymmetric T :=
  ⟨ofHilbertBasis b,
    (isSymmetric_iff_inner_basis_symm b (ofHilbertBasis_apply_basis b)).mpr hsymm⟩

/-- Garcia--Putinar theorem: a bounded operator $T$ on a complete complex Hilbert space $H$ is
complex symmetric if and only if $H$ admits an orthonormal Hilbert basis in which $T$ has a
symmetric matrix representation. -/
theorem isComplexSymmetric_iff_exists_hilbertBasis_symm {T : H →L[ℂ] H} :
    IsComplexSymmetric T ↔
      ∃ (S : Set H) (b : HilbertBasis S ℂ H),
        ∀ i j : S, ⟪b i, T (b j)⟫_ℂ = ⟪b j, T (b i)⟫_ℂ := by
  constructor
  · rintro ⟨J, hJ⟩
    obtain ⟨S, b, _, hfix⟩ := J.exists_hilbertBasis_fixed
    exact ⟨S, b, (isSymmetric_iff_inner_basis_symm b hfix).mp hJ⟩
  · rintro ⟨S, b, hsymm⟩
    exact IsComplexSymmetric.of_hilbertBasis_symm b hsymm

end GarciaPutinar

section Permanence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The adjoint of a $J$-symmetric operator is $J$-symmetric. -/
theorem IsSymmetric.adjoint {J : HilbertConjugation H} {T : H →L[ℂ] H}
    (hT : J.IsSymmetric T) : J.IsSymmetric (T†) := by
  intro x
  rw [ContinuousLinearMap.adjoint_adjoint, ← isSymmetric_iff_conj_eq_adjoint.mp hT x, J.involutive]

/-- The adjoint of a complex symmetric operator is complex symmetric. -/
theorem IsComplexSymmetric.adjoint {T : H →L[ℂ] H} (hT : IsComplexSymmetric T) :
    IsComplexSymmetric (T†) :=
  let ⟨J, hJ⟩ := hT; ⟨J, hJ.adjoint⟩

/-- The zero operator is $J$-symmetric for every Hilbert conjugation $J$. -/
theorem IsSymmetric.zero (J : HilbertConjugation H) : J.IsSymmetric (0 : H →L[ℂ] H) := by
  intro x
  simp

/-- The identity operator is $J$-symmetric for every Hilbert conjugation $J$. -/
theorem IsSymmetric.one (J : HilbertConjugation H) : J.IsSymmetric (1 : H →L[ℂ] H) := by
  intro x
  rw [ContinuousLinearMap.adjoint_one, one_apply_eq_self, one_apply_eq_self]

/-- The sum of two $J$-symmetric operators is $J$-symmetric. -/
theorem IsSymmetric.add {J : HilbertConjugation H} {S T : H →L[ℂ] H}
    (hS : J.IsSymmetric S) (hT : J.IsSymmetric T) : J.IsSymmetric (S + T) := by
  intro x
  simp only [add_apply, J.map_add, _root_.map_add, hS x, hT x]

/-- The negation of a $J$-symmetric operator is $J$-symmetric. -/
theorem IsSymmetric.neg {J : HilbertConjugation H} {T : H →L[ℂ] H}
    (hT : J.IsSymmetric T) : J.IsSymmetric (-T) := by
  intro x
  simp only [neg_apply, J.map_neg, _root_.map_neg, hT x]

/-- The difference of two $J$-symmetric operators is $J$-symmetric. -/
theorem IsSymmetric.sub {J : HilbertConjugation H} {S T : H →L[ℂ] H}
    (hS : J.IsSymmetric S) (hT : J.IsSymmetric T) : J.IsSymmetric (S - T) := by
  intro x
  simp only [sub_apply, J.map_sub, _root_.map_sub, hS x, hT x]

/-- Every complex scalar multiple of a $J$-symmetric operator is $J$-symmetric. -/
theorem IsSymmetric.smul {J : HilbertConjugation H} {T : H →L[ℂ] H}
    (c : ℂ) (hT : J.IsSymmetric T) : J.IsSymmetric (c • T) := by
  intro x
  simp only [smul_apply, J.map_smul, map_smulₛₗ, hT x]

/-- Every nonnegative integer power of a $J$-symmetric operator is $J$-symmetric. -/
theorem IsSymmetric.pow {J : HilbertConjugation H} {T : H →L[ℂ] H}
    (hT : J.IsSymmetric T) (n : ℕ) : J.IsSymmetric (T ^ n) := by
  induction n with
  | zero =>
    simpa only [pow_zero] using IsSymmetric.one J
  | succ n ih =>
    intro x
    have hadj : (T ^ (n + 1))† = (T†) ^ (n + 1) := by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
    rw [hadj, pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hT, ih]
    have hadj_n : (T ^ n)† = (T†) ^ n := by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
    rw [hadj_n]

/-- Unitary conjugation transports $J$-symmetry of $T$ to $(U J U^{-1})$-symmetry of
$U T U^{-1}$. -/
theorem IsSymmetric.conj_unitary {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {J : HilbertConjugation H} {T : H →L[ℂ] H}
    (hT : J.IsSymmetric T) (U : H ≃ₗᵢ[ℂ] K) :
    (J.conjUnitary U).IsSymmetric (U.conjStarAlgEquiv T) := by
  intro y
  have hadj : (U.conjStarAlgEquiv T)† = U.conjStarAlgEquiv (T†) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, map_star]
  rw [hadj]
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, conjUnitary_apply,
    U.symm_apply_apply]
  rw [hT]

/-- Complex symmetry is invariant under unitary equivalence. -/
theorem IsComplexSymmetric.conj_unitary {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {T : H →L[ℂ] H} (hT : IsComplexSymmetric T) (U : H ≃ₗᵢ[ℂ] K) :
    IsComplexSymmetric (U.conjStarAlgEquiv T) :=
  let ⟨J, hJ⟩ := hT; ⟨J.conjUnitary U, hJ.conj_unitary U⟩

end Permanence

section KernelRangeDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If $T$ is $J$-symmetric, then $J$ maps $\ker(T^\dagger)$ onto $\ker T$. -/
theorem IsSymmetric.ker_eq_map_ker_adjoint {J : HilbertConjugation H} {T : H →L[ℂ] H}
    (hT : J.IsSymmetric T) :
    (LinearMap.ker (T : H →ₗ[ℂ] H) : Set H) =
      J '' (LinearMap.ker ((T†) : H →ₗ[ℂ] H) : Set H) := by
  ext x
  simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Set.mem_image]
  constructor
  · intro hx
    refine ⟨J x, ?_, J.involutive x⟩
    rw [← hT x, hx, J.map_zero]
  · rintro ⟨y, hy, rfl⟩
    apply J.injective
    rw [hT (J y), J.involutive, hy, J.map_zero]

/-- For a $J$-symmetric operator $T$, $T$ is injective if and only if $T^\dagger$ is injective. -/
theorem IsSymmetric.injective_iff_adjoint_injective {J : HilbertConjugation H} {T : H →L[ℂ] H}
    (hT : J.IsSymmetric T) :
    Function.Injective T ↔ Function.Injective (T†) := by
  constructor
  · intro hinj x y hxy
    apply J.injective
    apply hinj
    apply J.injective
    rw [hT, hT, J.involutive, J.involutive, hxy]
  · intro hinj x y hxy
    apply J.injective
    apply hinj
    rw [← hT, ← hT, hxy]

/-- A complex symmetric operator is injective if and only if its adjoint is injective. -/
theorem IsComplexSymmetric.injective_iff_adjoint_injective {T : H →L[ℂ] H}
    (hT : IsComplexSymmetric T) :
    Function.Injective T ↔ Function.Injective (T†) :=
  let ⟨_, hJ⟩ := hT; hJ.injective_iff_adjoint_injective

/-- For a $J$-symmetric operator $T$, $T$ has dense range if and only if $T^\dagger$ has dense
range. -/
theorem IsSymmetric.denseRange_iff_adjoint_denseRange {J : HilbertConjugation H} {T : H →L[ℂ] H}
    (hT : J.IsSymmetric T) :
    DenseRange T ↔ DenseRange (T†) := by
  have hdense_iff_ker : ∀ A : H →L[ℂ] H, DenseRange A ↔ Function.Injective (A†) := by
    intro A
    have hr : DenseRange A ↔ (LinearMap.range (A : H →ₗ[ℂ] H)).topologicalClosure = ⊤ := by
      rw [← Submodule.dense_iff_topologicalClosure_eq_top]
      rfl
    rw [hr, Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range,
      LinearMap.ker_eq_bot]
    rfl
  rw [hdense_iff_ker T, hdense_iff_ker (T†), ContinuousLinearMap.adjoint_adjoint]
  exact hT.injective_iff_adjoint_injective.symm

/-- A complex symmetric operator has dense range if and only if its adjoint has dense range. -/
theorem IsComplexSymmetric.denseRange_iff_adjoint_denseRange {T : H →L[ℂ] H}
    (hT : IsComplexSymmetric T) :
    DenseRange T ↔ DenseRange (T†) :=
  let ⟨_, hJ⟩ := hT; hJ.denseRange_iff_adjoint_denseRange

/-- Under a $J$-symmetric operator $T$, $J(x)$ is cyclic for $T^\dagger$ if and only if $x$ is
cyclic for $T$. -/
theorem IsSymmetric.isCyclicVector_map_iff {J : HilbertConjugation H} {T : H →L[ℂ] H}
    (hT : J.IsSymmetric T) {x : H} :
    Dynamics.IsCyclicVector (T†) (J x) ↔ Dynamics.IsCyclicVector T x :=
  (Dynamics.isCyclicVector_map_antilinearIsometryEquiv_iff
    (J := J.toLinearIsometryEquiv) hT).symm

/-- A $J$-symmetric operator $T$ is cyclic if and only if $T^\dagger$ is cyclic. -/
theorem IsSymmetric.isCyclic_iff_adjoint {J : HilbertConjugation H} {T : H →L[ℂ] H}
    (hT : J.IsSymmetric T) :
    Dynamics.IsCyclic T ↔ Dynamics.IsCyclic (T†) :=
  Dynamics.isCyclic_iff_of_antilinearIsometryEquiv (J := J.toLinearIsometryEquiv) hT

/-- A complex symmetric operator $T$ is cyclic if and only if $T^\dagger$ is cyclic. -/
theorem IsComplexSymmetric.isCyclic_iff_adjoint {T : H →L[ℂ] H}
    (hT : IsComplexSymmetric T) :
    Dynamics.IsCyclic T ↔ Dynamics.IsCyclic (T†) :=
  let ⟨_, hJ⟩ := hT; hJ.isCyclic_iff_adjoint

/-- Under a $J$-symmetric operator $T$, $J(x)$ is supercyclic for $T^\dagger$ if and only if $x$
is supercyclic for $T$. -/
theorem IsSymmetric.isSupercyclicVector_map_iff {J : HilbertConjugation H} {T : H →L[ℂ] H}
    (hT : J.IsSymmetric T) {x : H} :
    Dynamics.IsSupercyclicVector (T†) (J x) ↔ Dynamics.IsSupercyclicVector T x :=
  (Dynamics.isSupercyclicVector_map_antilinearIsometryEquiv_iff
    (J := J.toLinearIsometryEquiv) hT).symm

/-- A $J$-symmetric operator $T$ is supercyclic if and only if $T^\dagger$ is supercyclic. -/
theorem IsSymmetric.isSupercyclic_iff_adjoint {J : HilbertConjugation H} {T : H →L[ℂ] H}
    (hT : J.IsSymmetric T) :
    Dynamics.IsSupercyclic T ↔ Dynamics.IsSupercyclic (T†) :=
  Dynamics.isSupercyclic_iff_of_antilinearIsometryEquiv (J := J.toLinearIsometryEquiv) hT

/-- A complex symmetric operator $T$ is supercyclic if and only if $T^\dagger$ is supercyclic. -/
theorem IsComplexSymmetric.isSupercyclic_iff_adjoint {T : H →L[ℂ] H}
    (hT : IsComplexSymmetric T) :
    Dynamics.IsSupercyclic T ↔ Dynamics.IsSupercyclic (T†) :=
  let ⟨_, hJ⟩ := hT; hJ.isSupercyclic_iff_adjoint

end KernelRangeDynamics

section Witnesses

/-- Every complex multiplication operator $z \mapsto c z$ on $\mathbb{C}$ is complex symmetric
(positive witness). -/
theorem isComplexSymmetric_complex_mul (c : ℂ) :
    IsComplexSymmetric (c • ContinuousLinearMap.id ℂ ℂ) :=
  ⟨complexConj, (IsSymmetric.one complexConj).smul c⟩

/-- The canonical unilateral right shift $S$ on $\ell^2(\mathbb{N}, \mathbb{C})$, defined by
$(S x)_0 = 0$ and $(S x)_{n + 1} = x_n$. -/
noncomputable def unilateralRightShift : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  let f : lp (fun _ : ℕ ↦ ℂ) 2 → ℕ → ℂ :=
    fun x n ↦ match n with | 0 => 0 | k + 1 => x k
  let hf : ∀ x, Memℓp (f x) 2 := fun x ↦ by
    have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [memℓp_gen_iff h2, ← summable_nat_add_iff 1]
    simpa [f] using (lp.memℓp x).summable h2
  let toFun : lp (fun _ : ℕ ↦ ℂ) 2 → lp (fun _ : ℕ ↦ ℂ) 2 := fun x ↦ ⟨f x, hf x⟩
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun x y ↦ by
        ext n
        rw [FunLike.coe_add, Pi.add_apply]
        cases n with
        | zero => exact (add_zero (0 : ℂ)).symm
        | succ k => rfl
      map_smul' := fun c x ↦ by
        ext n
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        cases n with
        | zero => exact (mul_zero c).symm
        | succ k => rfl }
    1 fun x ↦ by
      rw [one_mul]
      have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
      change ‖toFun x‖ ≤ ‖x‖
      rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
      refine le_of_eq (congrArg (· ^ (1 / (2 : ℝ≥0∞).toReal)) ?_)
      simp only [toFun, lp.coe_mk]
      rw [((hf x).summable h2).tsum_eq_zero_add]
      simp [f]

@[simp, grind =]
lemma unilateralRightShift_apply_zero (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    unilateralRightShift x 0 = 0 := rfl

@[simp, grind =]
lemma unilateralRightShift_apply_succ (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    unilateralRightShift x (n + 1) = x n := rfl

/-- The unilateral right shift on $\ell^2(\mathbb{N}, \mathbb{C})$ is injective while its adjoint
annihilates the $0$-th standard basis vector; consequently it is not complex symmetric (negative
witness on an infinite-dimensional Hilbert space). -/
theorem not_isComplexSymmetric_unilateralShift :
    ¬ IsComplexSymmetric unilateralRightShift := by
  intro hcs
  have hinj : Function.Injective unilateralRightShift := fun x y hxy ↦ by
    ext n; exact congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v (n + 1)) hxy
  have hadj_inj : Function.Injective (unilateralRightShift†) :=
    hcs.injective_iff_adjoint_injective.mp hinj
  let e0 : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  have he0_ne : e0 ≠ 0 := fun h0 ↦ by
    have hval := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 2 ↦ v 0) h0
    simp [e0, lp.single_apply] at hval
  have hadj_e0 : (unilateralRightShift†) e0 = 0 := by
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_zero_left, lp.inner_single_left]
    simp
  exact he0_ne (hadj_inj (by rw [hadj_e0, _root_.map_zero]))

end Witnesses

end HilbertConjugation
