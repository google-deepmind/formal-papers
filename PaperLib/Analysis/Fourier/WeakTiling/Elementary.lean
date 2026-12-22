module

public import PaperLib.Algebra.Tropical.Hypersurface.Defs
public import PaperLib.Analysis.Fourier.WeakTiling.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Pontryagin Pairing, Orthogonal Annihilators, and Cyclotomic Zero Lines

Self-duality of the elementary abelian group $(\mathbb{Z}/p\mathbb{Z})^d$ (`Fin d → ZMod p`) via
the $\mathbb{Z}/p\mathbb{Z}$-bilinear dot product pairing $x \mapsto \zeta_p^{t \cdot x}$,
subspace orthogonal annihilator duality (reusing `Submodule.dotOrthogonal` from
`PaperLib.Algebra.Tropical.Hypersurface.Defs`) and Fourier transforms of subspace indicators,
and cyclotomic zero-line invariance for indicator functions on finite abelian groups of exponent
dividing a prime $p$.

## Main declarations

* `ZMod.stdAddCharVec`, `ZMod.stdAddCharVecEquiv`: Pontryagin self-duality isomorphism
  $(\mathbb{Z}/p\mathbb{Z})^d \simeq_+ \widehat{(\mathbb{Z}/p\mathbb{Z})^d}$ via
  `ZMod.stdAddChar (dotProduct t x)`, together with scaling lemmas
  `ZMod.realDft_indicator_image_smul` and `ZMod.realDft_comp_smul_stdAddCharVec`.
* `Submodule.stdAddCharVec_mem_orthogonalAnnihilator_iff`,
  `AddChar.realDft_indicator_submodule_stdAddCharVec`: compatibility with
  `Submodule.dotOrthogonal` (from `PaperLib.Algebra.Tropical.Hypersurface.Defs`) and the
  subspace indicator DFT $\widehat{1_W} = |W|\,1_{W^\perp}$.
* `Submodule.card_mul_card_dotOrthogonal`, `Submodule.card_submodule_eq_pow_finrank`,
  `Submodule.zmod_dotOrthogonal_dotOrthogonal`, `Submodule.dotOrthogonal_antitone`,
  `Submodule.dotOrthogonal_injective`, `Submodule.dotOrthogonal_inf`,
  `Submodule.card_span_singleton`, `Submodule.finrank_span_singleton`: cardinality, `[NeZero p]`
  double-orthogonal involution, lattice duality, and line cardinality for $W^\perp$
  (complementing `Submodule.dotOrthogonal_sup` and `Submodule.finrank_add_finrank_dotOrthogonal`
  from `PaperLib.Algebra.Tropical.Hypersurface.Defs`).
* `AddChar.realDft_indicator_nsmul_eq_zero_iff`, `AddChar.realDft_indicator_zsmul_eq_zero_iff`,
  `AddChar.realDft_indicator_eq_zero_iff_card_filter_eq`,
  `AddChar.card_dvd_of_realDft_indicator_eq_zero`,
  `ZMod.realDft_indicator_smul_stdAddCharVec_eq_zero_iff`,
  `ZMod.realDft_indicator_image_smul_eq_zero_iff`: cyclotomic zero-line invariance and
  equidistribution of $p$-th roots of unity on Fourier zeros of indicator functions.
* `ZMod.zmodThreeVecLine`, `ZMod.zmodThreeZeroLineSet`, `ZMod.zmodThreeTwoPointSet`,
  `ZMod.mem_dotOrthogonal_zmodThree_witness`, `ZMod.notMem_dotOrthogonal_zmodThree_witness`,
  `ZMod.realDft_indicator_zmodThreeVecLine_witnesses`,
  `ZMod.realDft_indicator_zmodThreeZeroLineSet_zero_line`,
  `ZMod.realDft_indicator_zmodThree_negative_witnesses`,
  `ZMod.realDft_indicator_zmodThreeZeroLineSet_ne_zero`: concrete positive and negative witnesses
  on `Fin 2 → ZMod 3`.

## References

* Gergely Kiss, Dávid Matolcsi, Máté Matolcsi, Gábor Somlai, *Tiling and weak tiling in
  $(\mathbb{Z}_p)^d$*, arXiv:2212.05513 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

/-! ### Pontryagin Pairing on $(\mathbb{Z}/p\mathbb{Z})^d$ -/

namespace ZMod

section VecPairing

variable {p d : ℕ} [NeZero p]

/-- The additive character $x \mapsto \mathrm{stdAddChar}(t \cdot x)$ on
$(\mathbb{Z}/p\mathbb{Z})^d$ (`Fin d → ZMod p`) induced by a frequency vector `t`. -/
noncomputable def stdAddCharVec (t : Fin d → ZMod p) : AddChar (Fin d → ZMod p) ℂ where
  toFun x := stdAddChar (dotProduct t x)
  map_zero_eq_one' := by rw [dotProduct_zero, AddChar.map_zero_eq_one]
  map_add_eq_mul' x y := by rw [dotProduct_add, AddChar.map_add_eq_mul]

/-- Function-level definitional formula for `ZMod.stdAddCharVec`. -/
theorem stdAddCharVec_def (t : Fin d → ZMod p) :
    (stdAddCharVec t : (Fin d → ZMod p) → ℂ) = fun x ↦ stdAddChar (dotProduct t x) := by rfl

/-- Pointwise evaluation formula for `ZMod.stdAddCharVec`. -/
@[simp, grind =]
theorem stdAddCharVec_apply (t x : Fin d → ZMod p) :
    stdAddCharVec t x = stdAddChar (dotProduct t x) := by rfl

/-- The zero frequency vector induces the trivial additive character on `Fin d → ZMod p`. -/
@[simp]
theorem stdAddCharVec_zero : stdAddCharVec (0 : Fin d → ZMod p) = 0 := by
  ext x
  simp

/-- Additivity of `ZMod.stdAddCharVec` in the frequency vector. -/
theorem stdAddCharVec_add (t₁ t₂ : Fin d → ZMod p) :
    stdAddCharVec (t₁ + t₂) = stdAddCharVec t₁ + stdAddCharVec t₂ := by
  ext x
  rw [AddChar.add_apply, stdAddCharVec_apply, stdAddCharVec_apply, stdAddCharVec_apply,
    add_dotProduct, AddChar.map_add_eq_mul]

/-- Negation equivariance of `ZMod.stdAddCharVec` in the frequency vector. -/
theorem stdAddCharVec_neg (t : Fin d → ZMod p) :
    stdAddCharVec (-t) = -stdAddCharVec t := by
  ext x
  rw [AddChar.neg_apply, stdAddCharVec_apply, stdAddCharVec_apply, neg_dotProduct,
    dotProduct_neg]

/-- Bilinear scaling symmetry of `ZMod.stdAddCharVec`: $\chi_{kt}(x) = \chi_t(kx)$. -/
theorem stdAddCharVec_smul (k : ZMod p) (t x : Fin d → ZMod p) :
    stdAddCharVec (k • t) x = stdAddCharVec t (k • x) := by
  rw [stdAddCharVec_apply, stdAddCharVec_apply, smul_dotProduct, dotProduct_smul]

/-- Injectivity of the frequency-to-character map `ZMod.stdAddCharVec`. -/
theorem stdAddCharVec_injective : Function.Injective (stdAddCharVec (p := p) (d := d)) := by
  intro t₁ t₂ h
  ext i
  have hi := DFunLike.congr_fun h (Pi.single i 1)
  rw [stdAddCharVec_apply, stdAddCharVec_apply, dotProduct_single_one,
    dotProduct_single_one] at hi
  exact injective_stdAddChar hi

end VecPairing

section VecPairingEquiv

private noncomputable def stdAddCharVecAddMonoidHom (p d : ℕ) [NeZero p] :
    (Fin d → ZMod p) →+ AddChar (Fin d → ZMod p) ℂ where
  toFun := stdAddCharVec
  map_zero' := stdAddCharVec_zero
  map_add' := stdAddCharVec_add

private lemma stdAddCharVecAddMonoidHom_bijective (p d : ℕ) [NeZero p] :
    Function.Bijective (stdAddCharVecAddMonoidHom p d) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨stdAddCharVec_injective, AddChar.card_eq.symm⟩

/-- Canonical Pontryagin self-duality isomorphism
`Fin d → ZMod p ≃+ AddChar (Fin d → ZMod p) ℂ` sending $t$ to `ZMod.stdAddCharVec t`. -/
noncomputable def stdAddCharVecEquiv (p d : ℕ) [NeZero p] :
    (Fin d → ZMod p) ≃+ AddChar (Fin d → ZMod p) ℂ :=
  AddEquiv.ofBijective (stdAddCharVecAddMonoidHom p d)
    (stdAddCharVecAddMonoidHom_bijective p d)

/-- Function-level definitional formula for `ZMod.stdAddCharVecEquiv`. -/
theorem stdAddCharVecEquiv_def (p d : ℕ) [NeZero p] :
    (stdAddCharVecEquiv p d : (Fin d → ZMod p) → AddChar (Fin d → ZMod p) ℂ) =
      stdAddCharVec := by rfl

/-- Evaluation of `ZMod.stdAddCharVecEquiv` agrees with `ZMod.stdAddCharVec`. -/
@[simp, grind =]
theorem stdAddCharVecEquiv_apply (p d : ℕ) [NeZero p] (t : Fin d → ZMod p) :
    stdAddCharVecEquiv p d t = stdAddCharVec t := by rfl

/-- Bijectivity of `ZMod.stdAddCharVecEquiv`. -/
theorem stdAddCharVecEquiv_bijective (p d : ℕ) [NeZero p] :
    Function.Bijective (stdAddCharVecEquiv p d) :=
  (stdAddCharVecEquiv p d).bijective

/-- Left cancellation of `(ZMod.stdAddCharVecEquiv p d).symm` on `ZMod.stdAddCharVec`. -/
@[simp]
theorem stdAddCharVecEquiv_symm_stdAddCharVec {p d : ℕ} [NeZero p] (t : Fin d → ZMod p) :
    (stdAddCharVecEquiv p d).symm (stdAddCharVec t) = t :=
  (stdAddCharVecEquiv p d).symm_apply_apply t

/-- Right cancellation of `ZMod.stdAddCharVec` on `(ZMod.stdAddCharVecEquiv p d).symm`. -/
@[simp]
theorem stdAddCharVec_stdAddCharVecEquiv_symm {p d : ℕ} [NeZero p]
    (γ : AddChar (Fin d → ZMod p) ℂ) :
    stdAddCharVec ((stdAddCharVecEquiv p d).symm γ) = γ :=
  (stdAddCharVecEquiv p d).apply_symm_apply γ

end VecPairingEquiv

section DftScaling

variable {p d : ℕ} [Fact p.Prime]

/-- For a nonzero scalar $k \in \mathbb{Z}/p\mathbb{Z}$ ($p$ prime),
$\widehat{1_{kA}}(t) = \widehat{1_A}(kt)$. -/
theorem realDft_indicator_image_smul (k : ZMod p) (hk : k ≠ 0)
    (A : Finset (Fin d → ZMod p)) (t : Fin d → ZMod p) :
    AddChar.realDft (Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) : Set _) 1)
        (stdAddCharVec t) =
      AddChar.realDft (Set.indicator (A : Set (Fin d → ZMod p)) 1) (stdAddCharVec (k • t)) := by
  have hinj : Function.Injective (fun x : Fin d → ZMod p ↦ k • x) := by
    intro x y hxy
    ext i
    exact mul_left_cancel₀ hk (congrFun hxy i)
  rw [AddChar.realDft_indicator_apply, AddChar.realDft_indicator_apply,
    Finset.sum_image (fun x _ y _ h ↦ hinj h)]
  exact Finset.sum_congr rfl fun a _ ↦ (stdAddCharVec_smul k t a).symm

/-- For a nonzero scalar $k \in \mathbb{Z}/p\mathbb{Z}$ ($p$ prime), dilating the argument of
$f \colon (\mathbb{Z}/p\mathbb{Z})^d \to \mathbb{R}$ by $k$ scales the frequency by $k^{-1}$. -/
theorem realDft_comp_smul_stdAddCharVec (k : ZMod p) (hk : k ≠ 0)
    (f : (Fin d → ZMod p) → ℝ) (t : Fin d → ZMod p) :
    AddChar.realDft (fun x ↦ f (k • x)) (stdAddCharVec t) =
      AddChar.realDft f (stdAddCharVec (k⁻¹ • t)) := by
  let e : (Fin d → ZMod p) ≃ (Fin d → ZMod p) :=
    { toFun := fun x ↦ k • x
      invFun := fun y ↦ k⁻¹ • y
      left_inv := fun x ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hk, one_smul]
      right_inv := fun y ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hk, one_smul] }
  rw [AddChar.realDft_apply, AddChar.realDft_apply]
  refine Fintype.sum_equiv e (fun x ↦ stdAddCharVec t x * (f (k • x) : ℂ))
    (fun y ↦ stdAddCharVec (k⁻¹ • t) y * (f y : ℂ)) fun x ↦ ?_
  dsimp [e]
  have hchar : stdAddCharVec t x = stdAddCharVec (k⁻¹ • t) (k • x) := by
    have hx : x = k⁻¹ • (k • x) := by rw [smul_smul, inv_mul_cancel₀ hk, one_smul]
    conv_lhs => rw [hx, ← stdAddCharVec_smul k⁻¹ t (k • x)]
  rw [hchar]

end DftScaling

end ZMod

/-! ### Orthogonal Annihilators of Subspaces in $(\mathbb{Z}/p\mathbb{Z})^d$ -/

namespace Submodule

section DotOrthogonalBasic

/-- Compatibility between `Submodule.dotOrthogonal` and `AddSubgroup.orthogonalAnnihilator`
under `ZMod.stdAddCharVec`. -/
theorem stdAddCharVec_mem_orthogonalAnnihilator_iff {p d : ℕ} [NeZero p]
    (W : Submodule (ZMod p) (Fin d → ZMod p)) (t : Fin d → ZMod p) :
    ZMod.stdAddCharVec t ∈ W.toAddSubgroup.orthogonalAnnihilator ↔ t ∈ W.dotOrthogonal := by
  rw [AddSubgroup.mem_orthogonalAnnihilator_iff, mem_dotOrthogonal_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [ZMod.stdAddCharVec_apply, dotProduct_comm,
    ← (ZMod.stdAddChar (N := p)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff]

end DotOrthogonalBasic

end Submodule

namespace AddChar

/-- The discrete Fourier transform of the indicator of a submodule
$W \le (\mathbb{Z}/p\mathbb{Z})^d$ equals $|W|\,1_{W^\perp}$. -/
theorem realDft_indicator_submodule_stdAddCharVec {p d : ℕ} [NeZero p]
    (W : Submodule (ZMod p) (Fin d → ZMod p)) (t : Fin d → ZMod p) :
    realDft (Set.indicator (W : Set (Fin d → ZMod p)) 1) (ZMod.stdAddCharVec t) =
      @ite ℂ (t ∈ W.dotOrthogonal) (Classical.propDecidable _) (Nat.card W : ℂ) 0 := by
  classical
  have hind : (fun x : Fin d → ZMod p ↦
      ((Set.indicator (W : Set (Fin d → ZMod p))
        (1 : (Fin d → ZMod p) → ℝ) x : ℝ) : ℂ)) =
      (W.toAddSubgroup : Set (Fin d → ZMod p)).indicator (1 : (Fin d → ZMod p) → ℂ) := by
    ext x
    by_cases hx : x ∈ W
    · have hw : x ∈ (W : Set (Fin d → ZMod p)) := hx
      simp [hw]
    · have hw : x ∉ (W : Set (Fin d → ZMod p)) := hx
      simp [hw]
  rw [realDft_eq_dft_neg, hind, dft_indicator_subgroup_apply]
  have hmem : -ZMod.stdAddCharVec t ∈ W.toAddSubgroup.orthogonalAnnihilator ↔
      t ∈ W.dotOrthogonal := by
    rw [AddSubgroup.neg_mem_iff, Submodule.stdAddCharVec_mem_orthogonalAnnihilator_iff]
  have hcard : Nat.card W.toAddSubgroup = Nat.card W := rfl
  rw [hcard]
  by_cases ht : t ∈ W.dotOrthogonal
  · have hm : -ZMod.stdAddCharVec t ∈
        (W.toAddSubgroup.orthogonalAnnihilator : Set (AddChar (Fin d → ZMod p) ℂ)) :=
      hmem.mpr ht
    simp [ht, hm]
  · have hm : -ZMod.stdAddCharVec t ∉
        (W.toAddSubgroup.orthogonalAnnihilator : Set (AddChar (Fin d → ZMod p) ℂ)) :=
      mt hmem.mp ht
    simp [ht, hm]

end AddChar

namespace Submodule

section DotOrthogonalNeZero

variable {p d : ℕ} [NeZero p]

/-- Cardinality duality $|W| \cdot |W^\perp| = p^d$ for a submodule
$W \le (\mathbb{Z}/p\mathbb{Z})^d$. -/
theorem card_mul_card_dotOrthogonal (W : Submodule (ZMod p) (Fin d → ZMod p)) :
    Nat.card W * Nat.card W.dotOrthogonal = p ^ d := by
  let e : ↥W.dotOrthogonal ≃ ↥W.toAddSubgroup.orthogonalAnnihilator :=
    { toFun := fun ⟨t, ht⟩ ↦
        ⟨ZMod.stdAddCharVec t, (stdAddCharVec_mem_orthogonalAnnihilator_iff W t).mpr ht⟩
      invFun := fun ⟨γ, hγ⟩ ↦
        ⟨(ZMod.stdAddCharVecEquiv p d).symm γ,
          (stdAddCharVec_mem_orthogonalAnnihilator_iff W _).mp (by simpa using hγ)⟩
      left_inv := fun ⟨t, _⟩ ↦ Subtype.ext (ZMod.stdAddCharVecEquiv_symm_stdAddCharVec t)
      right_inv := fun ⟨γ, _⟩ ↦ Subtype.ext (ZMod.stdAddCharVec_stdAddCharVecEquiv_symm γ) }
  have hcard_orth : Nat.card W.dotOrthogonal = Nat.card W.toAddSubgroup.orthogonalAnnihilator :=
    Nat.card_congr e
  have hcard_W : Nat.card W = Nat.card W.toAddSubgroup := rfl
  have hlag := W.toAddSubgroup.card_mul_card_orthogonalAnnihilator
  rw [hcard_W, hcard_orth, hlag, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Double orthogonal annihilator identity $(W^\perp)^\perp = W$ on `Fin d → ZMod p` for
`[NeZero p]` (without requiring `p` to be prime). -/
@[simp]
theorem zmod_dotOrthogonal_dotOrthogonal (W : Submodule (ZMod p) (Fin d → ZMod p)) :
    W.dotOrthogonal.dotOrthogonal = W := by
  have hle : (W : Set (Fin d → ZMod p)) ⊆ (W.dotOrthogonal.dotOrthogonal : Set _) :=
    le_dotOrthogonal_dotOrthogonal W
  have hcard1 := card_mul_card_dotOrthogonal W
  have hcard2 := card_mul_card_dotOrthogonal W.dotOrthogonal
  have hpos : 0 < Nat.card W.dotOrthogonal := Nat.card_pos
  have hcard_eq : Nat.card W.dotOrthogonal.dotOrthogonal = Nat.card W := by nlinarith
  have hncard_eq : (W.dotOrthogonal.dotOrthogonal : Set (Fin d → ZMod p)).ncard ≤
      (W : Set (Fin d → ZMod p)).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact hcard_eq.le
  exact SetLike.coe_injective
    (Set.eq_of_subset_of_ncard_le hle hncard_eq (Set.toFinite _)).symm

omit [NeZero p] in
/-- Inclusion-reversing monotonicity of `Submodule.dotOrthogonal`. -/
theorem dotOrthogonal_antitone :
    Antitone (dotOrthogonal (R := ZMod p) (S := Fin d)) :=
  fun _ _ hle ↦ dotOrthogonal_anti hle

/-- Injectivity of `Submodule.dotOrthogonal` on `Fin d → ZMod p` for `[NeZero p]`. -/
theorem dotOrthogonal_injective :
    Function.Injective (dotOrthogonal (R := ZMod p) (S := Fin d)) := by
  intro W₁ W₂ h
  have h' := congrArg dotOrthogonal h
  simpa only [zmod_dotOrthogonal_dotOrthogonal] using h'

/-- Orthogonal annihilator turns meets into joins:
$(W_1 \sqcap W_2)^\perp = W_1^\perp \sqcup W_2^\perp$. -/
theorem dotOrthogonal_inf (W₁ W₂ : Submodule (ZMod p) (Fin d → ZMod p)) :
    (W₁ ⊓ W₂).dotOrthogonal = W₁.dotOrthogonal ⊔ W₂.dotOrthogonal := by
  have h := dotOrthogonal_sup W₁.dotOrthogonal W₂.dotOrthogonal
  rw [zmod_dotOrthogonal_dotOrthogonal, zmod_dotOrthogonal_dotOrthogonal] at h
  have h' := congrArg dotOrthogonal h
  simpa only [zmod_dotOrthogonal_dotOrthogonal] using h'.symm

end DotOrthogonalNeZero

section DotOrthogonalPrime

variable {p d : ℕ} [Fact p.Prime]

/-- Cardinality of a subspace $W \le (\mathbb{Z}/p\mathbb{Z})^d$ in terms of its
$\mathbb{F}_p$-dimension: $|W| = p^{\dim_{\mathbb{F}_p} W}$. -/
theorem card_submodule_eq_pow_finrank (W : Submodule (ZMod p) (Fin d → ZMod p)) :
    Nat.card W = p ^ Module.finrank (ZMod p) W := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := W), Nat.card_zmod]

/-- Dimension of the line spanned by a nonzero vector $v \in (\mathbb{Z}/p\mathbb{Z})^d$. -/
theorem finrank_span_singleton {v : Fin d → ZMod p} (hv : v ≠ 0) :
    Module.finrank (ZMod p) (Submodule.span (ZMod p) {v}) = 1 :=
  _root_.finrank_span_singleton hv

/-- Cardinality of the line spanned by a nonzero vector $v \in (\mathbb{Z}/p\mathbb{Z})^d$. -/
theorem card_span_singleton {v : Fin d → ZMod p} (hv : v ≠ 0) :
    Nat.card (Submodule.span (ZMod p) {v}) = p := by
  rw [card_submodule_eq_pow_finrank, finrank_span_singleton hv, pow_one]

end DotOrthogonalPrime

end Submodule

/-! ### Cyclotomic Zero-Line Invariance -/

namespace AddChar

section CyclotomicZeroLines

private def finEquivZMod (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun i := (i.val : ZMod p)
  invFun r := ⟨r.val, r.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_cast_of_lt i.isLt)
  right_inv r := ZMod.natCast_zmod_val r

private lemma isPrimitiveRoot_stdAddChar_one (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p)) p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h1 : ZMod.stdAddChar (1 : ZMod p) = Complex.exp (2 * Real.pi * Complex.I / p) := by
    rw [← ZMod.natCast_zmod_val (1 : ZMod p), show (1 : ZMod p).val = 1 from ZMod.val_one p]
    simpa using ZMod.stdAddChar_coe (N := p) 1
  rw [h1]
  exact Complex.isPrimitiveRoot_exp p hp

private lemma exists_zmod_eq_stdAddChar_of_pow_eq_one {p : ℕ} [Fact p.Prime] {z : ℂ}
    (hz : z ^ p = 1) : ∃ r : ZMod p, z = ZMod.stdAddChar r := by
  have hζ := isPrimitiveRoot_stdAddChar_one p
  obtain ⟨i, _, hi⟩ := hζ.eq_pow_of_pow_eq_one hz
  refine ⟨(i : ZMod p), ?_⟩
  rw [← hi, ← map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

private lemma sum_indicator_eq_sum_filter_mul {G : Type*} [AddCommGroup G] [Fintype G]
    {p : ℕ} [Fact p.Prime] (hexp : ∀ x : G, p • x = 0) (A : Finset G) (γ : AddChar G ℂ)
    (k : ℕ) :
    realDft (Set.indicator (A : Set G) 1) (k • γ) =
      ∑ i : Fin p,
        (((@Finset.filter G (fun a ↦ γ a = ZMod.stdAddChar (i.val : ZMod p))
            (Classical.decPred _) A).card : ℤ) : ℂ) *
          (ZMod.stdAddChar (1 : ZMod p) ^ k) ^ i.val := by
  classical
  rw [realDft_indicator_apply]
  let f : G → ZMod p := fun a ↦ Classical.choose (exists_zmod_eq_stdAddChar_of_pow_eq_one
    (p := p) (z := γ a) (by rw [← map_nsmul_eq_pow, hexp a, map_zero_eq_one]))
  have hf (a : G) : γ a = ZMod.stdAddChar (f a) :=
    Classical.choose_spec (exists_zmod_eq_stdAddChar_of_pow_eq_one
      (p := p) (z := γ a) (by rw [← map_nsmul_eq_pow, hexp a, map_zero_eq_one]))
  have hsum_fib : ∑ a ∈ A, (k • γ) a =
      ∑ r : ZMod p, ∑ a ∈ A.filter (fun a ↦ γ a = ZMod.stdAddChar r), (k • γ) a := by
    rw [← Finset.sum_fiberwise A f (fun a ↦ (k • γ) a)]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    exact ⟨fun hr ↦ by rw [hf a, hr], fun hγ ↦ ZMod.injective_stdAddChar (by rw [← hf a, hγ])⟩
  rw [hsum_fib]
  have heq_fin := Fintype.sum_equiv (finEquivZMod p)
    (fun i : Fin p ↦ ((@Finset.filter G (fun a ↦ γ a = ZMod.stdAddChar (i.val : ZMod p))
        (Classical.decPred _) A).card : ℂ) * (ZMod.stdAddChar (1 : ZMod p) ^ k) ^ i.val)
    (fun r : ZMod p ↦ ∑ a ∈ A.filter (fun a ↦ γ a = ZMod.stdAddChar r), (k • γ) a)
    fun i ↦ ?_
  · simpa only [Int.cast_natCast] using heq_fin.symm
  · have hfilt : @Finset.filter G (fun a ↦ γ a = ZMod.stdAddChar (i.val : ZMod p))
        (Classical.decPred _) A =
        A.filter (fun a ↦ γ a = ZMod.stdAddChar (finEquivZMod p i)) := by
      congr 1
    have hterm : ∑ a ∈ A.filter (fun a ↦ γ a = ZMod.stdAddChar (finEquivZMod p i)), (k • γ) a =
        ∑ _a ∈ A.filter (fun a ↦ γ a = ZMod.stdAddChar (finEquivZMod p i)),
          (ZMod.stdAddChar (1 : ZMod p) ^ k) ^ i.val := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha' : γ a = ZMod.stdAddChar (i.val : ZMod p) := (Finset.mem_filter.mp ha).2
      rw [AddChar.nsmul_apply, ha', ← mul_one (i.val : ZMod p), ← nsmul_eq_mul,
        map_nsmul_eq_pow, ← pow_mul, mul_comm i.val k, pow_mul]
    rw [hfilt, hterm, Finset.sum_const, nsmul_eq_mul]

/-- Cyclotomic zero-line invariance for natural-number dilations in exponent-$p$ finite abelian
groups: whenever $p$ is prime and $px = 0$ for all $x \in G$, any $k \in \mathbb{N}$ with
$p \nmid k$ satisfies $\widehat{1_A}(k\gamma) = 0 \iff \widehat{1_A}(\gamma) = 0$. -/
theorem realDft_indicator_nsmul_eq_zero_iff {G : Type*} [AddCommGroup G] [Fintype G]
    {p : ℕ} [Fact p.Prime] (hexp : ∀ x : G, p • x = 0) (A : Finset G) (γ : AddChar G ℂ)
    {k : ℕ} (hk : ¬ p ∣ k) :
    realDft (Set.indicator (A : Set G) 1) (k • γ) = 0 ↔
      realDft (Set.indicator (A : Set G) 1) γ = 0 := by
  let c : Fin p → ℤ := fun i ↦
    (@Finset.filter G (fun a ↦ γ a = ZMod.stdAddChar (i.val : ZMod p))
      (Classical.decPred _) A).card
  have h1 : realDft (Set.indicator (A : Set G) 1) γ =
      ∑ i : Fin p, (c i : ℂ) * (ZMod.stdAddChar (1 : ZMod p)) ^ i.val := by
    simpa only [one_smul, pow_one, c] using sum_indicator_eq_sum_filter_mul hexp A γ 1
  have hk_sum : realDft (Set.indicator (A : Set G) 1) (k • γ) =
      ∑ i : Fin p, (c i : ℂ) * (ZMod.stdAddChar (1 : ZMod p) ^ k) ^ i.val :=
    sum_indicator_eq_sum_filter_mul hexp A γ k
  have hζ₁ : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p)) p := isPrimitiveRoot_stdAddChar_one p
  have hcop : Nat.Coprime k p := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hk |>.symm
  have hζk : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) ^ k) p := hζ₁.pow_of_coprime k hcop
  rw [hk_sum, h1, IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int Fact.out hζk c,
    IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int Fact.out hζ₁ c]

/-- Cyclotomic zero-line invariance for integer dilations in exponent-$p$ finite abelian groups:
whenever $p$ is prime and $px = 0$ for all $x \in G$, any $k \in \mathbb{Z}$ with $p \nmid k$
satisfies $\widehat{1_A}(k\gamma) = 0 \iff \widehat{1_A}(\gamma) = 0$. -/
theorem realDft_indicator_zsmul_eq_zero_iff {G : Type*} [AddCommGroup G] [Fintype G]
    {p : ℕ} [Fact p.Prime] (hexp : ∀ x : G, p • x = 0) (A : Finset G) (γ : AddChar G ℂ)
    {k : ℤ} (hk : ¬ (p : ℤ) ∣ k) :
    realDft (Set.indicator (A : Set G) 1) (k • γ) = 0 ↔
      realDft (Set.indicator (A : Set G) 1) γ = 0 := by
  let m : ℕ := (k : ZMod p).val
  have hm_ndvd : ¬ p ∣ m := by
    intro hdiv
    have hz : (k : ZMod p) = 0 := by
      rw [← ZMod.natCast_zmod_val (k : ZMod p), (ZMod.natCast_eq_zero_iff m p).mpr hdiv]
    exact hk ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp hz)
  have hchar_eq : k • γ = m • γ := by
    ext x
    rw [AddChar.zsmul_apply, AddChar.nsmul_apply]
    have hγx_ne : γ x ≠ 0 := by
      intro h0
      have hn := γ.norm_apply x
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    have hpow_p : (γ x) ^ (p : ℤ) = 1 := by
      rw [zpow_natCast, ← map_nsmul_eq_pow, hexp x, map_zero_eq_one]
    have hcongr : (k : ZMod p) = (m : ZMod p) := (ZMod.natCast_zmod_val (k : ZMod p)).symm
    obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (k - m) p).mp (by
      push_cast; exact sub_eq_zero.mpr hcongr)
    have hkm : k = (m : ℤ) + (p : ℤ) * t := by linarith
    rw [hkm, zpow_add₀ hγx_ne, zpow_mul, hpow_p, one_zpow, mul_one, zpow_natCast]
  rw [hchar_eq]
  exact realDft_indicator_nsmul_eq_zero_iff hexp A γ hm_ndvd

/-- Equidistribution characterization of indicator Fourier zeros in exponent-$p$ finite abelian
groups: $\widehat{1_A}(\gamma) = 0$ iff each $p$-th root of unity $\zeta_p^r$ ($r \in
\mathbb{Z}/p\mathbb{Z}$) occurs with multiplicity $|A|/p$ among $\{\gamma(a) : a \in A\}$. -/
theorem realDft_indicator_eq_zero_iff_card_filter_eq {G : Type*} [AddCommGroup G] [Fintype G]
    {p : ℕ} [Fact p.Prime] (hexp : ∀ x : G, p • x = 0) (A : Finset G) (γ : AddChar G ℂ) :
    realDft (Set.indicator (A : Set G) 1) γ = 0 ↔
      ∀ r : ZMod p,
        (@Finset.filter G (fun a ↦ γ a = ZMod.stdAddChar r)
          (Classical.decPred _) A).card * p = A.card := by
  classical
  let c : Fin p → ℤ := fun i ↦
    (@Finset.filter G (fun a ↦ γ a = ZMod.stdAddChar (i.val : ZMod p))
      (Classical.decPred _) A).card
  have h1 : realDft (Set.indicator (A : Set G) 1) γ =
      ∑ i : Fin p, (c i : ℂ) * (ZMod.stdAddChar (1 : ZMod p)) ^ i.val := by
    simpa only [one_smul, pow_one, c] using sum_indicator_eq_sum_filter_mul hexp A γ 1
  have hζ₁ : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p)) p := isPrimitiveRoot_stdAddChar_one p
  have hsum_cards :
      ∑ r : ZMod p, (@Finset.filter G (fun a ↦ γ a = ZMod.stdAddChar r)
        (Classical.decPred _) A).card = A.card := by
    let f : G → ZMod p := fun a ↦ Classical.choose (exists_zmod_eq_stdAddChar_of_pow_eq_one
      (p := p) (z := γ a) (by rw [← map_nsmul_eq_pow, hexp a, map_zero_eq_one]))
    have hf (a : G) : γ a = ZMod.stdAddChar (f a) :=
      Classical.choose_spec (exists_zmod_eq_stdAddChar_of_pow_eq_one
        (p := p) (z := γ a) (by rw [← map_nsmul_eq_pow, hexp a, map_zero_eq_one]))
    have hfib := Finset.card_eq_sum_card_fiberwise (s := A) (t := (Finset.univ : Finset (ZMod p)))
      (f := f) (fun _ _ ↦ Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl fun r _ ↦ congrArg Finset.card ?_
    ext a
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro _
    exact ⟨fun hγ ↦ ZMod.injective_stdAddChar (by rw [← hf a, hγ]), fun hr ↦ by rw [hf a, hr]⟩
  rw [h1, IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int Fact.out hζ₁ c]
  constructor
  · intro h r
    have hconst : ∀ s : ZMod p,
        (@Finset.filter G (fun a ↦ γ a = ZMod.stdAddChar s) (Classical.decPred _) A).card =
          (@Finset.filter G (fun a ↦ γ a = ZMod.stdAddChar r) (Classical.decPred _) A).card := by
      intro s
      obtain ⟨i, hi⟩ := (finEquivZMod p).surjective s
      obtain ⟨j, hj⟩ := (finEquivZMod p).surjective r
      have hi' : (i.val : ZMod p) = s := hi
      have hj' : (j.val : ZMod p) = r := hj
      have hij := Int.ofNat.inj (h i j)
      rw [← hi', ← hj']
      exact hij
    calc (@Finset.filter G (fun a ↦ γ a = ZMod.stdAddChar r) (Classical.decPred _) A).card * p
        = ∑ _s : ZMod p, (@Finset.filter G (fun a ↦ γ a = ZMod.stdAddChar r)
            (Classical.decPred _) A).card := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm]
      _ = ∑ s : ZMod p, (@Finset.filter G (fun a ↦ γ a = ZMod.stdAddChar s)
            (Classical.decPred _) A).card :=
          Finset.sum_congr rfl fun s _ ↦ (hconst s).symm
      _ = A.card := hsum_cards
  · intro hr i j
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    have hri := hr (i.val : ZMod p)
    have hrj := hr (j.val : ZMod p)
    have hnat : (@Finset.filter G (fun a ↦ γ a = ZMod.stdAddChar (i.val : ZMod p))
          (Classical.decPred _) A).card =
        (@Finset.filter G (fun a ↦ γ a = ZMod.stdAddChar (j.val : ZMod p))
          (Classical.decPred _) A).card :=
      Nat.eq_of_mul_eq_mul_right hp_pos (hri.trans hrj.symm)
    simp only [c, hnat]

/-- Divisibility obstruction for indicator Fourier zeros in exponent-$p$ finite abelian groups:
if $\widehat{1_A}(\gamma) = 0$ for some $\gamma \in \widehat{G}$, then $p \mid |A|$. -/
theorem card_dvd_of_realDft_indicator_eq_zero {G : Type*} [AddCommGroup G] [Fintype G]
    {p : ℕ} [Fact p.Prime] (hexp : ∀ x : G, p • x = 0) {A : Finset G} {γ : AddChar G ℂ}
    (hγ : realDft (Set.indicator (A : Set G) 1) γ = 0) : p ∣ A.card := by
  have hcard := ((realDft_indicator_eq_zero_iff_card_filter_eq hexp A γ).mp hγ) 0
  exact ⟨_, hcard.symm.trans (mul_comm _ _)⟩

end CyclotomicZeroLines

end AddChar

namespace ZMod

section ElementaryZeroLines

variable {p d : ℕ} [Fact p.Prime]

private lemma prime_nsmul_eq_zero (x : Fin d → ZMod p) : p • x = 0 := by
  ext i
  rw [Pi.smul_apply, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, Pi.zero_apply]

/-- Zero-line invariance on $(\mathbb{Z}/p\mathbb{Z})^d$: for any nonzero
$k \in \mathbb{Z}/p\mathbb{Z}$, $\widehat{1_A}(kt) = 0 \iff \widehat{1_A}(t) = 0$. -/
theorem realDft_indicator_smul_stdAddCharVec_eq_zero_iff (k : ZMod p) (hk : k ≠ 0)
    (A : Finset (Fin d → ZMod p)) (t : Fin d → ZMod p) :
    AddChar.realDft (Set.indicator (A : Set (Fin d → ZMod p)) 1) (stdAddCharVec (k • t)) = 0 ↔
      AddChar.realDft (Set.indicator (A : Set (Fin d → ZMod p)) 1) (stdAddCharVec t) = 0 := by
  have hndvd : ¬ p ∣ k.val := fun hdvd ↦ hk (by
    rw [← natCast_zmod_val k, (natCast_eq_zero_iff k.val p).mpr hdvd])
  have hsmul : k.val • stdAddCharVec t = stdAddCharVec (k • t) := by
    ext x
    rw [AddChar.nsmul_apply, stdAddCharVec_apply, stdAddCharVec_apply, smul_dotProduct,
      smul_eq_mul, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_zmod_val]
  rw [← hsmul]
  exact AddChar.realDft_indicator_nsmul_eq_zero_iff prime_nsmul_eq_zero A (stdAddCharVec t) hndvd

/-- Dilation invariance of the Fourier zero set of $1_A$ on $(\mathbb{Z}/p\mathbb{Z})^d$: for any
nonzero $k \in \mathbb{Z}/p\mathbb{Z}$, $\widehat{1_{kA}}(t) = 0 \iff \widehat{1_A}(t) = 0$. -/
theorem realDft_indicator_image_smul_eq_zero_iff (k : ZMod p) (hk : k ≠ 0)
    (A : Finset (Fin d → ZMod p)) (t : Fin d → ZMod p) :
    AddChar.realDft (Set.indicator ((A.image (k • ·) : Finset (Fin d → ZMod p)) : Set _) 1)
        (stdAddCharVec t) = 0 ↔
      AddChar.realDft (Set.indicator (A : Set (Fin d → ZMod p)) 1) (stdAddCharVec t) = 0 := by
  rw [realDft_indicator_image_smul k hk A t,
    realDft_indicator_smul_stdAddCharVec_eq_zero_iff k hk A t]

end ElementaryZeroLines

/-! ### Concrete Positive and Negative Witnesses on `Fin 2 → ZMod 3` -/

section Witnesses

/-- The 1-dimensional subspace $\mathrm{span}_{\mathbb{F}_3}\{(1, 1)\}$ inside `Fin 2 → ZMod 3`. -/
def zmodThreeVecLine : Submodule (ZMod 3) (Fin 2 → ZMod 3) :=
  Submodule.span (ZMod 3) {![(1 : ZMod 3), 1]}

theorem zmodThreeVecLine_def :
    zmodThreeVecLine = Submodule.span (ZMod 3) {![(1 : ZMod 3), 1]} := by rfl

/-- The 3-element subset $\{(0, 0), (1, 0), (2, 1)\} \subseteq (\mathbb{Z}/3\mathbb{Z})^2$
whose Fourier transform vanishes on the punctured line $\{(1, 0), (2, 0)\}$. -/
def zmodThreeZeroLineSet : Finset (Fin 2 → ZMod 3) :=
  {![(0 : ZMod 3), 0], ![1, 0], ![2, 1]}

theorem zmodThreeZeroLineSet_def :
    zmodThreeZeroLineSet = ({![(0 : ZMod 3), 0], ![1, 0], ![2, 1]} : Finset (Fin 2 → ZMod 3)) := by
  rfl

/-- The 2-element subset $\{(0, 0), (1, 0)\} \subseteq (\mathbb{Z}/3\mathbb{Z})^2$, whose
indicator Fourier transform never vanishes because $3 \nmid 2$. -/
def zmodThreeTwoPointSet : Finset (Fin 2 → ZMod 3) :=
  {![(0 : ZMod 3), 0], ![1, 0]}

theorem zmodThreeTwoPointSet_def :
    zmodThreeTwoPointSet = ({![(0 : ZMod 3), 0], ![1, 0]} : Finset (Fin 2 → ZMod 3)) := by
  rfl

/-- Positive subspace annihilator witness on `Fin 2 → ZMod 3`: $(1, 2)$ lies in the orthogonal
annihilator of $\mathrm{span}\{(1, 1)\}$, which has cardinality $3$ and dimension $1$. -/
theorem mem_dotOrthogonal_zmodThree_witness :
    (![(1 : ZMod 3), 2] : Fin 2 → ZMod 3) ∈ zmodThreeVecLine.dotOrthogonal ∧
      Nat.card zmodThreeVecLine = 3 ∧
      Module.finrank (ZMod 3) zmodThreeVecLine = 1 ∧
      Nat.card zmodThreeVecLine.dotOrthogonal = 3 := by
  have hv_ne : (![(1 : ZMod 3), 1] : Fin 2 → ZMod 3) ≠ 0 := by decide
  have hmem : (![(1 : ZMod 3), 2] : Fin 2 → ZMod 3) ∈ zmodThreeVecLine.dotOrthogonal := by
    rw [Submodule.mem_dotOrthogonal_iff]
    intro x hx
    rw [zmodThreeVecLine_def, Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [smul_dotProduct, smul_eq_mul]
    have hdot : dotProduct (![(1 : ZMod 3), 1] : Fin 2 → ZMod 3) ![1, 2] = 0 := by decide
    rw [hdot, mul_zero]
  have hcard_line : Nat.card zmodThreeVecLine = 3 :=
    Submodule.card_span_singleton hv_ne
  have hrank_line : Module.finrank (ZMod 3) zmodThreeVecLine = 1 :=
    Submodule.finrank_span_singleton hv_ne
  have hmul := Submodule.card_mul_card_dotOrthogonal zmodThreeVecLine
  rw [hcard_line] at hmul
  exact ⟨hmem, hcard_line, hrank_line, by omega⟩

/-- Negative subspace annihilator witness on `Fin 2 → ZMod 3`: $(1, 0)$ does not lie in the
orthogonal annihilator of $\mathrm{span}\{(1, 1)\}$. -/
theorem notMem_dotOrthogonal_zmodThree_witness :
    (![(1 : ZMod 3), 0] : Fin 2 → ZMod 3) ∉ zmodThreeVecLine.dotOrthogonal := by
  intro hmem
  have hv : (![(1 : ZMod 3), 1] : Fin 2 → ZMod 3) ∈ zmodThreeVecLine :=
    Submodule.subset_span (Set.mem_singleton _)
  have hzero := (Submodule.mem_dotOrthogonal_iff.mp hmem) _ hv
  have hne : dotProduct (![(1 : ZMod 3), 1] : Fin 2 → ZMod 3) ![1, 0] ≠ 0 := by decide
  exact hne hzero

/-- Positive and negative indicator DFT witnesses for the subspace `ZMod.zmodThreeVecLine` on
`Fin 2 → ZMod 3`. -/
theorem realDft_indicator_zmodThreeVecLine_witnesses :
    AddChar.realDft (Set.indicator (zmodThreeVecLine : Set (Fin 2 → ZMod 3)) 1)
        (stdAddCharVec ![1, 2]) = 3 ∧
      AddChar.realDft (Set.indicator (zmodThreeVecLine : Set (Fin 2 → ZMod 3)) 1)
        (stdAddCharVec ![1, 0]) = 0 := by
  rw [AddChar.realDft_indicator_submodule_stdAddCharVec,
    AddChar.realDft_indicator_submodule_stdAddCharVec]
  simp only [mem_dotOrthogonal_zmodThree_witness.1, notMem_dotOrthogonal_zmodThree_witness,
    ↓reduceIte, mem_dotOrthogonal_zmodThree_witness.2.1]
  norm_num

/-- Positive zero-line witness on `Fin 2 → ZMod 3`: for $A = \{(0, 0), (1, 0), (2, 1)\}$,
$\widehat{1_A}$ vanishes along the nonzero line
$\{k(1, 0) : k \in (\mathbb{Z}/3\mathbb{Z})^\times\}$ (at $(1, 0)$ and $(2, 0)$), and vanishes on
$2A$ as well. -/
theorem realDft_indicator_zmodThreeZeroLineSet_zero_line :
    AddChar.realDft (Set.indicator (zmodThreeZeroLineSet : Set (Fin 2 → ZMod 3)) 1)
        (stdAddCharVec ![1, 0]) = 0 ∧
      AddChar.realDft (Set.indicator (zmodThreeZeroLineSet : Set (Fin 2 → ZMod 3)) 1)
        (stdAddCharVec ((2 : ZMod 3) • ![1, 0])) = 0 ∧
      AddChar.realDft
        (Set.indicator ((zmodThreeZeroLineSet.image ((2 : ZMod 3) • ·) :
          Finset (Fin 2 → ZMod 3)) : Set (Fin 2 → ZMod 3)) 1)
        (stdAddCharVec (![(1 : ZMod 3), 0] : Fin 2 → ZMod 3)) = 0 := by
  have h10 : AddChar.realDft (Set.indicator (zmodThreeZeroLineSet : Set (Fin 2 → ZMod 3)) 1)
      (stdAddCharVec ![1, 0]) = 0 := by
    rw [AddChar.realDft_indicator_apply, zmodThreeZeroLineSet_def,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have hd0 : dotProduct (![(1 : ZMod 3), 0] : Fin 2 → ZMod 3) ![0, 0] = 0 := by decide
    have hd1 : dotProduct (![(1 : ZMod 3), 0] : Fin 2 → ZMod 3) ![1, 0] = 1 := by decide
    have hd2 : dotProduct (![(1 : ZMod 3), 0] : Fin 2 → ZMod 3) ![2, 1] = 2 := by decide
    rw [stdAddCharVec_apply, hd0, AddChar.map_zero_eq_one,
      stdAddCharVec_apply, hd1, stdAddCharVec_apply, hd2]
    have hne : (stdAddChar (N := 3)) ≠ 0 := fun h ↦
      (by decide : (1 : ZMod 3) ≠ 0) (injective_stdAddChar
        ((DFunLike.congr_fun h 1).trans (stdAddChar (N := 3)).map_zero_eq_one.symm))
    have hsum : ∑ r : ZMod 3, stdAddChar r = 0 := by
      rw [AddChar.sum_eq_ite, ite_eq_right_iff]
      exact fun h ↦ absurd h hne
    have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, AddChar.map_zero_eq_one] at hsum
    exact hsum
  have hk2 : (2 : ZMod 3) ≠ 0 := by decide
  exact ⟨h10,
    (realDft_indicator_smul_stdAddCharVec_eq_zero_iff 2 hk2 zmodThreeZeroLineSet ![1, 0]).mpr h10,
    (realDft_indicator_image_smul_eq_zero_iff 2 hk2 zmodThreeZeroLineSet ![1, 0]).mpr h10⟩

/-- Negative zero-line witnesses on `Fin 2 → ZMod 3`: `ZMod.zmodThreeZeroLineSet` does not vanish
at $k = 0$ (sharpness of `k ≠ 0`), and the 2-element set `ZMod.zmodThreeTwoPointSet` never
vanishes anywhere on $\widehat{(\mathbb{Z}/3\mathbb{Z})^2}$ since $3 \nmid 2$. -/
theorem realDft_indicator_zmodThree_negative_witnesses (t : Fin 2 → ZMod 3) :
    AddChar.realDft (Set.indicator (zmodThreeZeroLineSet : Set (Fin 2 → ZMod 3)) 1)
        (stdAddCharVec ((0 : ZMod 3) • ![1, 0])) ≠ 0 ∧
      AddChar.realDft (Set.indicator (zmodThreeTwoPointSet : Set (Fin 2 → ZMod 3)) 1)
        (stdAddCharVec t) ≠ 0 := by
  have hzero : AddChar.realDft (Set.indicator (zmodThreeZeroLineSet : Set (Fin 2 → ZMod 3)) 1)
      (stdAddCharVec ((0 : ZMod 3) • ![1, 0])) ≠ 0 := by
    rw [zero_smul, stdAddCharVec_zero, AddChar.realDft_indicator_zero]
    have hcard : zmodThreeZeroLineSet.card = 3 := by decide
    rw [hcard]
    norm_num
  have htwo : AddChar.realDft (Set.indicator (zmodThreeTwoPointSet : Set (Fin 2 → ZMod 3)) 1)
      (stdAddCharVec t) ≠ 0 := by
    intro h0
    have hdvd : 3 ∣ zmodThreeTwoPointSet.card :=
      AddChar.card_dvd_of_realDft_indicator_eq_zero
        (fun x ↦ prime_nsmul_eq_zero x) h0
    have hcard : zmodThreeTwoPointSet.card = 2 := by decide
    rw [hcard] at hdvd
    exact absurd hdvd (by decide)
  exact ⟨hzero, htwo⟩

/-- Negative equidistribution witness on `Fin 2 → ZMod 3`: although $3 \mid |A|$ for
`ZMod.zmodThreeZeroLineSet`, its Fourier transform is nonzero at $(0, 1)$ since $\zeta_3^0 = 1$
occurs twice rather than once. -/
theorem realDft_indicator_zmodThreeZeroLineSet_ne_zero :
    AddChar.realDft (Set.indicator (zmodThreeZeroLineSet : Set (Fin 2 → ZMod 3)) 1)
      (stdAddCharVec ![0, 1]) ≠ 0 := by
  classical
  intro h0
  have heq := (AddChar.realDft_indicator_eq_zero_iff_card_filter_eq
    (fun x ↦ prime_nsmul_eq_zero x) zmodThreeZeroLineSet
    (stdAddCharVec (![(0 : ZMod 3), 1] : Fin 2 → ZMod 3))).mp h0 0
  have hcard : zmodThreeZeroLineSet.card = 3 := by decide
  have hv0 : stdAddCharVec (![(0 : ZMod 3), 1] : Fin 2 → ZMod 3) ![0, 0] =
      stdAddChar (0 : ZMod 3) := by
    have hd : dotProduct (![(0 : ZMod 3), 1] : Fin 2 → ZMod 3) ![0, 0] = 0 := by decide
    rw [stdAddCharVec_apply, hd]
  have hv1 : stdAddCharVec (![(0 : ZMod 3), 1] : Fin 2 → ZMod 3) ![1, 0] =
      stdAddChar (0 : ZMod 3) := by
    have hd : dotProduct (![(0 : ZMod 3), 1] : Fin 2 → ZMod 3) ![1, 0] = 0 := by decide
    rw [stdAddCharVec_apply, hd]
  have hv2 : stdAddCharVec (![(0 : ZMod 3), 1] : Fin 2 → ZMod 3) ![2, 1] ≠
      stdAddChar (0 : ZMod 3) := by
    have hd : dotProduct (![(0 : ZMod 3), 1] : Fin 2 → ZMod 3) ![2, 1] = 1 := by decide
    rw [stdAddCharVec_apply, hd]
    exact injective_stdAddChar.ne (by decide)
  have hfilt : @Finset.filter (Fin 2 → ZMod 3)
      (fun a ↦ stdAddCharVec (![(0 : ZMod 3), 1] : Fin 2 → ZMod 3) a =
        stdAddChar (0 : ZMod 3)) (Classical.decPred _) zmodThreeZeroLineSet =
      {![(0 : ZMod 3), 0], ![1, 0]} := by
    ext x
    simp only [Finset.mem_filter, zmodThreeZeroLineSet_def, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hx⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hx hv2
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hv0⟩
      · exact ⟨Or.inr (Or.inl rfl), hv1⟩
  have hfilt_card : (@Finset.filter (Fin 2 → ZMod 3)
      (fun a ↦ stdAddCharVec (![(0 : ZMod 3), 1] : Fin 2 → ZMod 3) a =
        stdAddChar (0 : ZMod 3)) (Classical.decPred _) zmodThreeZeroLineSet).card = 2 := by
    rw [hfilt]
    decide
  rw [hfilt_card, hcard] at heq
  omega

end Witnesses

end ZMod
