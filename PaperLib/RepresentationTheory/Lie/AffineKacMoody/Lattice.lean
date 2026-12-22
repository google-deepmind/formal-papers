module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.LinearAlgebra.Determinant
public import PaperLib.RepresentationTheory.Lie.AffineKacMoody.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Untwisted Affine Kac–Moody Lattices, Integrable Dominant Weights, and String Exponents

Reusable lattice-theoretic and representation-theoretic foundations under standard Lean axioms
for untwisted affine Kac–Moody Lie algebras:

* `PaperLib.AffineKacMoody.finiteWeightLattice`, `PaperLib.AffineKacMoody.finiteRootLattice`,
  `PaperLib.AffineKacMoody.longRootSublattice`: the finite weight lattice $P_{\mathrm{wt}}$, root
  lattice $Q$, and long-root sublattice $M_{\mathrm{long}}$, the chain
  $M_{\mathrm{long}} \le Q \le P_{\mathrm{wt}}$, evenness of $M_{\mathrm{long}}$, integrality of
  $(P_{\mathrm{wt}} \mid M_{\mathrm{long}})$, Weyl-group invariance, and finiteness of
  $P_{\mathrm{wt}} / k M_{\mathrm{long}}$ for $k \ge 1$.
* `PaperLib.AffineKacMoody.det_weightEquiv_weylGroup`: agreement of the determinant of the Weyl
  group representation on $M$ with `TauCeti.weylSign`.
* `PaperLib.AffineKacMoody.affineWeylVector`, `PaperLib.AffineKacMoody.IsIntegrableDominantWeight`,
  `PaperLib.AffineKacMoody.stringExponent`: the affine Weyl vector
  $\rho_{\mathrm{aff}} = (\bar{\rho}, h^\vee, 0)$, integrable dominant weights $P_+^k$, finiteness
  of $P_+^k$, and the Kac–Peterson string-function modular anomaly exponent $s_\Lambda(\lambda)$.

## References

* Peter Bouwknegt, Shane Chern, Bolin Han, *q-Identities for parafermion theories*,
  arXiv:2403.03464 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set Function
open scoped Pointwise

namespace PaperLib.AffineKacMoody

section Lattices

variable {ι M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {P : RootPairing ι ℚ M N} (b : P.Base)

/-- The finite weight lattice $P_{\mathrm{wt}} \subset M$, consisting of weights $x \in M$
satisfying $\langle x, \alpha_i^\vee \rangle \in \mathbb{Z}$ for all simple roots
$i \in b.\mathrm{support}$. -/
def finiteWeightLattice : AddSubgroup M where
  carrier := {x : M | ∀ i : b.support, ∃ z : ℤ, P.coroot' i x = z}
  zero_mem' _ := ⟨0, by simp⟩
  add_mem' {x y} hx hy i := by
    obtain ⟨a, ha⟩ := hx i; obtain ⟨c, hc⟩ := hy i
    exact ⟨a + c, by simp only [map_add, ha, hc, Int.cast_add]⟩
  neg_mem' {x} hx i := by
    obtain ⟨a, ha⟩ := hx i
    exact ⟨-a, by simp only [map_neg, ha, Int.cast_neg]⟩

theorem mem_finiteWeightLattice_iff {x : M} :
    x ∈ finiteWeightLattice b ↔ ∀ i : b.support, ∃ z : ℤ, P.coroot' i x = z := by rfl

/-- An element of `finiteWeightLattice b` pairs integrally with every coroot $\alpha_j^\vee$
($j : \iota$). -/
theorem mem_finiteWeightLattice_iff_forall {x : M} :
    x ∈ finiteWeightLattice b ↔ ∀ j : ι, ∃ z : ℤ, P.coroot' j x = z := by
  refine ⟨fun hx j ↦ ?_, fun hx i ↦ hx i⟩
  suffices ∀ y ∈ Submodule.span ℤ (P.coroot '' b.support), ∃ z : ℤ, P.toLinearMap x y = z from
    this (P.coroot j) (b.coroot_mem_span_int j)
  intro y hy
  induction hy using Submodule.span_induction with
  | mem u hu => obtain ⟨i, hi, rfl⟩ := hu; exact hx ⟨i, hi⟩
  | zero => exact ⟨0, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, ha⟩ := hu; obtain ⟨c, hc⟩ := hv
    exact ⟨a + c, by simp only [map_add, ha, hc, Int.cast_add]⟩
  | smul n u _ hu =>
    obtain ⟨a, ha⟩ := hu
    exact ⟨n * a, by simp only [map_zsmul, ha, zsmul_eq_mul, Int.cast_mul]⟩

/-- The finite root lattice $Q \subset M$, spanned over $\mathbb{Z}$ by the roots. -/
def finiteRootLattice (_ : P.Base) : AddSubgroup M :=
  (P.rootSpan ℤ).toAddSubgroup

theorem root_mem_finiteRootLattice (i : ι) : P.root i ∈ finiteRootLattice b :=
  Submodule.subset_span (Set.mem_range_self i)

/-- The long-root / coroot-identified sublattice $M_{\mathrm{long}} \subset M$, spanned over
$\mathbb{Z}$ by $\frac{2}{(\alpha_i \mid \alpha_i)} \alpha_i$ for $i \in b.\mathrm{support}$. -/
@[expose]
def longRootSublattice [Fintype ι] [Nonempty ι] : AddSubgroup M :=
  AddSubgroup.closure
    (Set.range fun i : b.support ↦ (2 / normalizedRootForm b (P.root i) (P.root i)) • P.root i)

theorem longRootGen_mem_longRootSublattice [Fintype ι] [Nonempty ι] (i : b.support) :
    (2 / normalizedRootForm b (P.root i) (P.root i)) • P.root i ∈ longRootSublattice b :=
  AddSubgroup.subset_closure (Set.mem_range_self i)

/-- Inclusion $M_{\mathrm{long}} \le Q$ of the long-root sublattice in the finite root lattice. -/
theorem longRootSublattice_le_finiteRootLattice [Fintype ι] [Nonempty ι]
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] :
    longRootSublattice b ≤ finiteRootLattice b := by
  rw [longRootSublattice, AddSubgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  dsimp only
  obtain ⟨c, _, hc⟩ := two_div_normalizedRootForm_root_eq_int b i
  rw [hc, Int.cast_smul_eq_zsmul]
  exact zsmul_mem (root_mem_finiteRootLattice b i) c

/-- Inclusion $Q \le P_{\mathrm{wt}}$ of the finite root lattice in the finite weight lattice. -/
theorem finiteRootLattice_le_finiteWeightLattice [P.IsCrystallographic] :
    finiteRootLattice b ≤ finiteWeightLattice b := by
  intro x hx i
  change x ∈ P.rootSpan ℤ at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    refine ⟨P.pairingIn ℤ j i, ?_⟩
    rw [P.root_coroot'_eq_pairing, ← P.algebraMap_pairingIn ℤ]; simp
  | zero => exact ⟨0, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, ha⟩ := hu; obtain ⟨c, hc⟩ := hv
    exact ⟨a + c, by simp only [map_add, ha, hc, Int.cast_add]⟩
  | smul n u _ hu =>
    obtain ⟨a, ha⟩ := hu
    exact ⟨n * a, by simp only [map_zsmul, ha, zsmul_eq_mul, Int.cast_mul]⟩

/-- Integrality of the pairing $(P_{\mathrm{wt}} \mid M_{\mathrm{long}}) \subseteq \mathbb{Z}$. -/
theorem normalizedRootForm_mem_int_of_mem_finiteWeightLattice_of_mem_longRootSublattice
    [Fintype ι] [Nonempty ι] [P.IsRootSystem] {x y : M}
    (hx : x ∈ finiteWeightLattice b) (hy : y ∈ longRootSublattice b) :
    ∃ z : ℤ, normalizedRootForm b x y = z := by
  induction hy using AddSubgroup.closure_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    rw [normalizedRootForm_right_longRootGen b i x]; exact hx i
  | zero => exact ⟨0, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, ha⟩ := hu; obtain ⟨c, hc⟩ := hv
    exact ⟨a + c, by simp only [map_add, ha, hc, Int.cast_add]⟩
  | neg u _ hu =>
    obtain ⟨a, ha⟩ := hu
    exact ⟨-a, by simp only [map_neg, ha, Int.cast_neg]⟩

/-- Evenness of `longRootSublattice b`: $(\gamma \mid \gamma) \in 2\mathbb{Z}$ for all
$\gamma \in M_{\mathrm{long}}$. -/
theorem even_normalizedRootForm_of_mem_longRootSublattice [Fintype ι] [Nonempty ι]
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] {γ : M}
    (hγ : γ ∈ longRootSublattice b) :
    ∃ z : ℤ, normalizedRootForm b γ γ = 2 * z := by
  induction hγ using AddSubgroup.closure_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    dsimp only
    obtain ⟨c, _, hc⟩ := two_div_normalizedRootForm_root_eq_int b i
    refine ⟨c, ?_⟩
    rw [normalizedRootForm_right_longRootGen b i, map_smul, smul_eq_mul,
      P.root_coroot'_eq_pairing, P.pairing_same, hc]
    ring
  | zero => exact ⟨0, by simp⟩
  | add u v hu_mem hv_mem hu hv =>
    obtain ⟨a, ha⟩ := hu; obtain ⟨c, hc⟩ := hv
    obtain ⟨d, hd⟩ :=
      normalizedRootForm_mem_int_of_mem_finiteWeightLattice_of_mem_longRootSublattice b
        (finiteRootLattice_le_finiteWeightLattice b
          (longRootSublattice_le_finiteRootLattice b hu_mem))
        hv_mem
    refine ⟨a + c + d, ?_⟩
    simp only [map_add, LinearMap.add_apply, normalizedRootForm_symm b v u, ha, hc, hd]
    push_cast; ring
  | neg u _ hu =>
    obtain ⟨a, ha⟩ := hu
    exact ⟨a, by simp only [map_neg, LinearMap.neg_apply, neg_neg, ha]⟩

/-- Weyl-group invariance of `finiteWeightLattice b`. -/
theorem weylGroup_smul_mem_finiteWeightLattice
    (w : P.weylGroup) {x : M} (hx : x ∈ finiteWeightLattice b) :
    w • x ∈ finiteWeightLattice b := by
  rw [mem_finiteWeightLattice_iff_forall] at hx ⊢
  intro j
  change ∃ z : ℤ, P.coroot' j ((w : P.Aut) • x) = z
  rw [P.coroot'_smul]
  exact hx _

/-- Weyl-group invariance of `longRootSublattice b`. -/
theorem weylGroup_smul_mem_longRootSublattice [Fintype ι] [Nonempty ι] [P.IsRootSystem]
    [P.IsCrystallographic] (w : P.weylGroup) {γ : M} (hγ : γ ∈ longRootSublattice b) :
    w • γ ∈ longRootSublattice b := by
  have hback (k : ι) :
      (2 / normalizedRootForm b (P.root k) (P.root k)) • P.root k =
        (P.RootForm (P.root b.highestRoot) (P.root b.highestRoot) / 2) •
          P.PolarizationEquiv.symm (P.coroot k) := by
    have hk_ne : P.RootForm (P.root k) (P.root k) ≠ 0 :=
      (P.rootForm_pos_of_ne_zero (by simp) (P.ne_zero k)).ne'
    have hθ_ne : P.RootForm (P.root b.highestRoot) (P.root b.highestRoot) ≠ 0 :=
      (P.rootForm_pos_of_ne_zero (by simp) (P.ne_zero b.highestRoot)).ne'
    rw [P.polarizationEquiv_symm_apply_coroot (i := k), smul_smul]
    congr 1; simp only [normalizedRootForm_apply]; field_simp [hk_ne, hθ_ne]
  have hgen : ∀ j : ι,
      (2 / normalizedRootForm b (P.root j) (P.root j)) • P.root j ∈ longRootSublattice b := by
    intro j
    rw [hback j]
    suffices ∀ y ∈ Submodule.span ℤ (P.coroot '' b.support),
        (P.RootForm (P.root b.highestRoot) (P.root b.highestRoot) / 2) •
          P.PolarizationEquiv.symm y ∈ longRootSublattice b from
      this (P.coroot j) (b.coroot_mem_span_int j)
    intro y hy
    induction hy using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, hi, rfl⟩ := hu
      rw [← hback i]; exact longRootGen_mem_longRootSublattice b ⟨i, hi⟩
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, smul_add]; exact add_mem hu hv
    | smul n u _ hu => rw [map_zsmul, smul_comm]; exact zsmul_mem hu n
  have hrefl : ∀ (j : ι) {u : M}, u ∈ longRootSublattice b →
      P.reflection j u ∈ longRootSublattice b := by
    intro j u hu
    induction hu using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [RootPairing.reflection_apply]
      refine sub_mem (longRootGen_mem_longRootSublattice b i) ?_
      have hpair :
          P.coroot' j ((2 / normalizedRootForm b (P.root i) (P.root i)) • P.root i) =
            (2 / normalizedRootForm b (P.root j) (P.root j)) * P.pairing j i := by
        rw [map_smul, smul_eq_mul, P.root_coroot'_eq_pairing]
        have h1 := normalizedRootForm_self_mul_coroot' b i (P.root j)
        have h2 := normalizedRootForm_self_mul_coroot' b j (P.root i)
        rw [P.root_coroot'_eq_pairing] at h1 h2
        rw [normalizedRootForm_symm b (P.root j) (P.root i)] at h1
        have hi_ne := normalizedRootForm_root_ne_zero b i
        have hj_ne := normalizedRootForm_root_ne_zero b j
        field_simp [hi_ne, hj_ne]; linarith
      rw [hpair, mul_smul]
      have hpi : P.pairing j i = (P.pairingIn ℤ j i : ℚ) := by
        simpa using (P.algebraMap_pairingIn ℤ j i).symm
      rw [hpi, Int.cast_smul_eq_zsmul, smul_comm]
      exact zsmul_mem (hgen j) (P.pairingIn ℤ j i)
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | neg u _ hu => rw [map_neg]; exact neg_mem hu
  obtain ⟨g, hg⟩ := w
  revert γ
  induction hg using RootPairing.weylGroup.induction with
  | mem j => intro γ hγ; exact hrefl j hγ
  | one => intro γ hγ; change (1 : P.Aut) • γ ∈ longRootSublattice b; simpa using hγ
  | mul g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
    intro γ hγ; change (g₁ * g₂) • γ ∈ longRootSublattice b; rw [mul_smul]; exact ih₁ (ih₂ hγ)

/-- `affineDiagramAction b σ` preserves `finiteWeightLattice b`. -/
theorem affineDiagramAction_finitePart_mem_finiteWeightLattice [Finite ι] [Nonempty ι]
    [P.IsRootSystem] [P.IsCrystallographic] {σ : Equiv.Perm (Option b.support)}
    (hσ : σ ∈ TauCeti.matrixSymmetryGroup b.affineCartanMatrix)
    {μ : AffineWeight M} (hμ : μ.finitePart ∈ finiteWeightLattice b) :
    (affineDiagramAction b σ μ).finitePart ∈ finiteWeightLattice b := by
  intro i
  rw [← affineCorootPairing_some b i, affineCorootPairing_affineDiagramAction b hσ (some i) μ]
  cases h : σ⁻¹ (some i) with
  | none =>
    obtain ⟨z, hz⟩ := (mem_finiteWeightLattice_iff_forall b).mp hμ b.highestRoot
    refine ⟨μ.level - z, ?_⟩; simp [hz]
  | some l => rw [affineCorootPairing_some]; exact hμ l

private lemma det_reflection_eq_neg_one (b : P.Base) [P.IsRootSystem] (i : ι) :
    LinearMap.det (P.reflection i : M →ₗ[ℚ] M) = -1 := by
  have hfin : Module.Finite ℚ M := Module.Finite.of_basis b.toWeightBasis
  have hfree : Module.Free ℚ M := Module.Free.of_basis b.toWeightBasis
  let W : Submodule ℚ M := LinearMap.ker (P.coroot' i)
  have hW_inv : W ≤ W.comap (P.reflection i : M →ₗ[ℚ] M) := by
    intro x hx; rw [Submodule.mem_comap]
    change P.coroot' i (P.reflection i x) = 0
    simp [RootPairing.reflection_apply, show P.coroot' i x = 0 from hx]
  have hW_free : Module.Free ℚ W := inferInstance
  have hW_fin : Module.Finite ℚ W := inferInstance
  have hQ_free : Module.Free ℚ (M ⧸ W) := inferInstance
  rw [LinearMap.det_eq_det_mul_det W (P.reflection i : M →ₗ[ℚ] M) hW_inv]
  have hdetW : ((P.reflection i : M →ₗ[ℚ] M).restrict hW_inv).det = 1 := by
    have h_id : (P.reflection i : M →ₗ[ℚ] M).restrict hW_inv = LinearMap.id := by
      ext ⟨x, hx⟩; simp [RootPairing.reflection_apply, show P.coroot' i x = 0 from hx]
    rw [h_id, LinearMap.det_id]
  have hdetQ : (W.mapQ W (P.reflection i : M →ₗ[ℚ] M) hW_inv).det = -1 := by
    have h_neg : W.mapQ W (P.reflection i : M →ₗ[ℚ] M) hW_inv = -LinearMap.id := by
      refine LinearMap.ext fun q ↦ ?_
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W q
      simp only [Submodule.mapQ_apply, LinearMap.neg_apply,
        LinearMap.id_coe, id_eq, ← Submodule.Quotient.mk_neg, Submodule.Quotient.eq]
      change P.coroot' i (P.reflection i x - -x) = 0
      rw [RootPairing.reflection_apply, map_sub, map_sub, map_neg, map_smul, smul_eq_mul,
        P.root_coroot'_eq_pairing, P.pairing_same]
      ring
    rw [h_neg]
    have hrank : Module.finrank ℚ (M ⧸ W) = 1 := by
      have hsurj : Function.Surjective (P.coroot' i) := fun q ↦
        ⟨(q / 2) • P.root i, by simp [P.root_coroot'_eq_pairing]⟩
      rw [((P.coroot' i).quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_self]
    let bQ : Module.Basis (Fin 1) ℚ (M ⧸ W) := Module.finBasisOfFinrankEq ℚ (M ⧸ W) hrank
    rw [← LinearMap.det_toMatrix bQ, Matrix.det_fin_one]
    simp
  rw [hdetW, hdetQ, one_mul]

private lemma det_weylGroup_eq_one_or_neg_one (b : P.Base) [P.IsRootSystem] (w : P.weylGroup) :
    LinearMap.det ((w : P.Aut).weightEquiv : M →ₗ[ℚ] M) = 1 ∨
      LinearMap.det ((w : P.Aut).weightEquiv : M →ₗ[ℚ] M) = -1 := by
  obtain ⟨g, hg⟩ := w
  induction hg using RootPairing.weylGroup.induction with
  | mem i =>
    right
    have hrefl :
        ((RootPairing.Equiv.reflection P i).weightEquiv : M →ₗ[ℚ] M) =
          (P.reflection i : M →ₗ[ℚ] M) := by ext x; simp
    rw [hrefl]; exact det_reflection_eq_neg_one b i
  | one => left; simp
  | mul g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
    have hcomp :
        ((g₁ * g₂).weightEquiv : M →ₗ[ℚ] M) =
          (g₁.weightEquiv : M →ₗ[ℚ] M).comp (g₂.weightEquiv : M →ₗ[ℚ] M) := by ext x; simp
    rw [hcomp, LinearMap.det_comp]
    rcases ih₁ with h1 | h1 <;> rcases ih₂ with h2 | h2 <;> simp [h1, h2]

/-- The determinant of a Weyl group element acting on $M$ agrees with the sign character
`TauCeti.weylSign P b w`. -/
theorem det_weightEquiv_weylGroup [Finite ι] [P.IsRootSystem] [P.IsCrystallographic]
    [P.IsReduced] (w : P.weylGroup) :
    LinearMap.det ((w : P.Aut).weightEquiv : M →ₗ[ℚ] M) =
      ((TauCeti.weylSign P b w : ℤ) : ℚ) := by
  let detHom : P.weylGroup →* ℤˣ :=
    { toFun := fun u ↦
        if LinearMap.det ((u : P.Aut).weightEquiv : M →ₗ[ℚ] M) = 1 then 1 else -1
      map_one' := by simp
      map_mul' := fun u₁ u₂ ↦ by
        have hlin :
            (((u₁ * u₂ : P.weylGroup) : P.Aut).weightEquiv : M →ₗ[ℚ] M) =
              ((u₁ : P.Aut).weightEquiv : M →ₗ[ℚ] M).comp
                ((u₂ : P.Aut).weightEquiv : M →ₗ[ℚ] M) := by ext x; simp
        rw [hlin, LinearMap.det_comp]
        rcases det_weylGroup_eq_one_or_neg_one b u₁ with h1 | h1 <;>
          rcases det_weylGroup_eq_one_or_neg_one b u₂ with h2 | h2
        · simp [h1, h2]
        · rw [h1, h2]; norm_num
        · rw [h1, h2]; norm_num
        · rw [h1, h2]; norm_num }
  have hsign : detHom = TauCeti.weylSign P b := by
    refine TauCeti.eq_weylSign_of_forall_ofIdx P b fun i ↦ ?_
    have hrefl :
        (((RootPairing.weylGroup.ofIdx P i : P.weylGroup) : P.Aut).weightEquiv : M →ₗ[ℚ] M) =
          (P.reflection i : M →ₗ[ℚ] M) := by ext x; simp
    dsimp only [detHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hrefl, det_reflection_eq_neg_one b i]; norm_num
  have hw := congrFun (congrArg DFunLike.coe hsign) w
  dsimp only [detHom, MonoidHom.coe_mk, OneHom.coe_mk] at hw
  split_ifs at hw with h1
  · rw [h1, ← hw]; simp
  · rw [← hw, (det_weylGroup_eq_one_or_neg_one b w).resolve_left h1]; simp

/-- Equivalence identifying `finiteWeightLattice b` with `b.support → ℤ` via simple-coroot
pairings. -/
def finiteWeightLatticeEquivFun [P.IsRootSystem] :
    finiteWeightLattice b ≃+ (b.support → ℤ) where
  toFun x i := (x.property i).choose
  invFun z :=
    ⟨∑ i : b.support, z i • fundamentalWeight b i,
      fun l ↦ ⟨z l, coroot'_sum_fundamentalWeight b z l⟩⟩
  left_inv x := by
    ext
    change ∑ i : b.support, (x.property i).choose • fundamentalWeight b i = (x : M)
    conv_rhs => rw [eq_sum_coroot'_smul_fundamentalWeight b (x : M)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Int.cast_smul_eq_zsmul ℚ]
    congr 1
    exact (x.property i).choose_spec.symm
  right_inv z := by
    ext i
    dsimp only
    apply Int.cast_injective (α := ℚ)
    rw [← (⟨z i, coroot'_sum_fundamentalWeight b z i⟩ :
      ∃ w : ℤ, P.coroot' i (∑ j : b.support, z j • fundamentalWeight b j) = w).choose_spec,
      coroot'_sum_fundamentalWeight b z i]
  map_add' x y := by
    ext i
    apply Int.cast_injective (α := ℚ)
    have hx := (x.property i).choose_spec
    have hy := (y.property i).choose_spec
    have hxy := ((x + y).property i).choose_spec
    simp only [AddSubgroup.coe_add, map_add, Int.cast_add, Pi.add_apply] at hxy ⊢
    linarith

/-- The $i$-th coordinate of `finiteWeightLatticeEquivFun b x` is the integer coroot pairing
$\langle x, \alpha_i^\vee \rangle$. -/
theorem coroot'_eq_finiteWeightLatticeEquivFun [P.IsRootSystem]
    (x : finiteWeightLattice b) (i : b.support) :
    P.coroot' i (x : M) = (finiteWeightLatticeEquivFun b x i : ℚ) :=
  (x.property i).choose_spec

/-- There exists a positive integer $D \ge 1$ multiplying the entire finite weight lattice
into `longRootSublattice b`. -/
theorem exists_pos_nat_smul_finiteWeightLattice_le_longRootSublattice [Fintype ι] [Nonempty ι]
    [P.IsRootSystem] :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ x ∈ finiteWeightLattice b, (D : ℤ) • x ∈ longRootSublattice b := by
  classical
  have hex : ∀ j : b.support,
      ∃ d : ℕ, 1 ≤ d ∧ (d : ℤ) • fundamentalWeight b j ∈ longRootSublattice b := by
    intro j
    let c : b.support → ℚ := fun i ↦
      b.toWeightBasis.repr (fundamentalWeight b j) i *
        (normalizedRootForm b (P.root i) (P.root i) / 2)
    have hc : ∑ i : b.support,
        c i • ((2 / normalizedRootForm b (P.root i) (P.root i)) • P.root i) =
          fundamentalWeight b j := by
      conv_rhs => rw [← b.toWeightBasis.sum_repr (fundamentalWeight b j)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne := normalizedRootForm_root_ne_zero b i
      rw [b.toWeightBasis_apply, smul_smul]
      congr 1
      dsimp only [c]
      field_simp [hne]
    obtain ⟨d, hd_def⟩ : ∃ d : ℕ, d = ∏ i : b.support, (c i).den := ⟨_, rfl⟩
    refine ⟨d, hd_def ▸ Finset.one_le_prod fun i _ ↦ (c i).pos, ?_⟩
    have hd_eq :
        (d : ℤ) • fundamentalWeight b j =
          ∑ i : b.support, (((d : ℚ) * c i).num) •
            ((2 / normalizedRootForm b (P.root i) (P.root i)) • P.root i) := by
      rw [← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, ← hc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, ← Int.cast_smul_eq_zsmul ℚ]
      congr 1
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun l : b.support ↦ (c l).den) (Finset.mem_univ i)
      have hden_ne : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_nz
      have hd_val : (d : ℚ) = ((c i).den : ℚ) * (q : ℚ) := by
        have h1 : d = (c i).den * q := hd_def.trans hq; exact_mod_cast h1
      have hprod : (d : ℚ) * c i = ((q * (c i).num : ℤ) : ℚ) := by
        calc (d : ℚ) * c i
            = (((c i).den : ℚ) * (q : ℚ)) * (((c i).num : ℚ) / ((c i).den : ℚ)) := by
                rw [hd_val]; congr 1; exact (Rat.num_div_den (c i)).symm
          _ = (q : ℚ) * ((c i).num : ℚ) := by field_simp [hden_ne]
          _ = ((q * (c i).num : ℤ) : ℚ) := by push_cast; ring
      rw [hprod, Rat.num_intCast]
    rw [hd_eq]
    exact sum_mem fun i _ ↦ zsmul_mem (longRootGen_mem_longRootSublattice b i) _
  choose d hd_pos hd_mem using hex
  obtain ⟨D, hD_def⟩ : ∃ D : ℕ, D = ∏ j : b.support, d j := ⟨_, rfl⟩
  refine ⟨D, hD_def ▸ Finset.one_le_prod fun j _ ↦ hd_pos j, fun x hx ↦ ?_⟩
  have hx_eq :
      x = ∑ j : b.support, finiteWeightLatticeEquivFun b ⟨x, hx⟩ j • fundamentalWeight b j :=
    (congrArg Subtype.val ((finiteWeightLatticeEquivFun b).left_inv ⟨x, hx⟩)).symm
  rw [hx_eq, Finset.smul_sum]
  refine sum_mem fun j _ ↦ ?_
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ j)
  have hD_val : (D : ℤ) = (d j : ℤ) * (q : ℤ) := by
    have h1 : D = d j * q := hD_def.trans hq; exact_mod_cast h1
  have hsmul :
      (D : ℤ) • (finiteWeightLatticeEquivFun b ⟨x, hx⟩ j • fundamentalWeight b j) =
        (finiteWeightLatticeEquivFun b ⟨x, hx⟩ j * (q : ℤ)) •
          ((d j : ℤ) • fundamentalWeight b j) := by
    rw [smul_smul, smul_smul, hD_val]; ring_nf
  rw [hsmul]
  exact zsmul_mem (hd_mem j) _

/-- Existence of a positive level-multiplier modulus $N \ge 1$ making $N (\cdot \mid \cdot)$
an even integral lattice pairing on `finiteWeightLattice b`. -/
theorem exists_level_multiplier_modulus [Fintype ι] [Nonempty ι] [P.IsRootSystem] :
    ∃ N : ℕ, 1 ≤ N ∧
      (∀ x ∈ finiteWeightLattice b, ∀ y ∈ finiteWeightLattice b,
        ∃ z : ℤ, (N : ℚ) * normalizedRootForm b x y = z) ∧
      (∀ x ∈ finiteWeightLattice b,
        ∃ z : ℤ, (N : ℚ) * normalizedRootForm b x x = 2 * z) := by
  obtain ⟨D, hD_pos, hD_mem⟩ := exists_pos_nat_smul_finiteWeightLattice_le_longRootSublattice b
  refine ⟨2 * D, by omega, fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨z, hz⟩ :=
      normalizedRootForm_mem_int_of_mem_finiteWeightLattice_of_mem_longRootSublattice b hx
        (hD_mem y hy)
    refine ⟨2 * z, ?_⟩
    have hmul : ((2 * D : ℕ) : ℚ) * normalizedRootForm b x y =
        2 * normalizedRootForm b x ((D : ℤ) • y) := by
      rw [map_zsmul, zsmul_eq_mul, Nat.cast_mul]; push_cast; ring
    rw [hmul, hz]; push_cast; ring
  · obtain ⟨z, hz⟩ :=
      normalizedRootForm_mem_int_of_mem_finiteWeightLattice_of_mem_longRootSublattice b hx
        (hD_mem x hx)
    refine ⟨z, ?_⟩
    have hmul : ((2 * D : ℕ) : ℚ) * normalizedRootForm b x x =
        2 * normalizedRootForm b x ((D : ℤ) • x) := by
      rw [map_zsmul, zsmul_eq_mul, Nat.cast_mul]; push_cast; ring
    rw [hmul, hz]

/-- Finiteness of the quotient $P_{\mathrm{wt}} / k M_{\mathrm{long}}$ for any positive integer
$k \ge 1$. -/
theorem finite_weightLattice_quotient_scaled_longRootSublattice [Fintype ι] [Nonempty ι]
    [P.IsRootSystem] (k : ℕ) (hk : 1 ≤ k) :
    Finite ((finiteWeightLattice b) ⧸
      (k • longRootSublattice b).comap (finiteWeightLattice b).subtype) := by
  obtain ⟨D, hD_pos, hD_mem⟩ := exists_pos_nat_smul_finiteWeightLattice_le_longRootSublattice b
  have hkD_pos : 0 < k * D := Nat.mul_pos hk hD_pos
  have hkD_ne : ((k * D : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hkD_pos.ne'
  let f : (b.support → Fin (k * D)) →
      (finiteWeightLattice b) ⧸
        (k • longRootSublattice b).comap (finiteWeightLattice b).subtype :=
    fun r ↦ QuotientAddGroup.mk
      ((finiteWeightLatticeEquivFun b).symm fun j ↦ (r j : ℤ))
  refine Finite.of_surjective f fun q ↦ ?_
  induction q using QuotientAddGroup.induction_on with | H x =>
  let z : b.support → ℤ := finiteWeightLatticeEquivFun b x
  let r : b.support → Fin (k * D) := fun j ↦
    ⟨(z j % ((k * D : ℕ) : ℤ)).toNat, by
      have h0 : 0 ≤ z j % ((k * D : ℕ) : ℤ) := Int.emod_nonneg _ hkD_ne
      have hlt : z j % ((k * D : ℕ) : ℤ) < ((k * D : ℕ) : ℤ) :=
        Int.emod_lt_of_pos _ (Int.natCast_pos.mpr hkD_pos)
      exact Int.ofNat_lt.mp (by rwa [Int.toNat_of_nonneg h0])⟩
  refine ⟨r, ?_⟩
  rw [QuotientAddGroup.eq, AddSubgroup.mem_comap, map_add, map_neg, AddSubgroup.coe_subtype,
    neg_add_eq_sub, AddSubgroup.mem_smul_pointwise_iff_exists]
  let q_vec : b.support → ℤ := fun j ↦ z j / ((k * D : ℕ) : ℤ)
  let y : finiteWeightLattice b := (finiteWeightLatticeEquivFun b).symm q_vec
  refine ⟨(D : ℤ) • (y : M), hD_mem y y.property, ?_⟩
  have hdiff :
      (x : M) - ((finiteWeightLatticeEquivFun b).symm fun j ↦ (r j : ℤ) : M) =
        ((k * D : ℕ) : ℤ) • (y : M) := by
    have hx_eq :
        x - (finiteWeightLatticeEquivFun b).symm (fun j ↦ (r j : ℤ)) =
          ((k * D : ℕ) : ℤ) • y := by
      apply (finiteWeightLatticeEquivFun b).injective
      ext j
      rw [map_sub, map_zsmul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
      dsimp only [Pi.sub_apply, Pi.smul_apply, z, q_vec, r]
      rw [zsmul_eq_mul]
      have h0 : 0 ≤ finiteWeightLatticeEquivFun b x j % ((k * D : ℕ) : ℤ) :=
        Int.emod_nonneg _ hkD_ne
      rw [Int.toNat_of_nonneg h0]
      exact sub_eq_of_eq_add' (Int.emod_add_mul_ediv _ _).symm
    exact congrArg Subtype.val hx_eq
  rw [hdiff, ← natCast_zsmul, smul_smul, Nat.cast_mul]

/-- Integer-level version of `finite_weightLattice_quotient_scaled_longRootSublattice`. -/
theorem finite_weightLattice_quotient_zsmul_longRootSublattice [Fintype ι] [Nonempty ι]
    [P.IsRootSystem] (k : ℤ) (hk : 1 ≤ k) :
    Finite ((finiteWeightLattice b) ⧸
      (k • longRootSublattice b).comap (finiteWeightLattice b).subtype) := by
  have hkeq : k • longRootSublattice b = k.toNat • longRootSublattice b := by
    ext x
    simp only [AddSubgroup.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, by rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega)]⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, by rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega)]⟩
  rw [hkeq]
  exact finite_weightLattice_quotient_scaled_longRootSublattice b k.toNat (by omega)

end Lattices

/-! ### 5. Affine Weyl Vector, Integrable Dominant Weights, and String Exponents -/

section DominantAndExponent

variable {ι M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {P : RootPairing ι ℚ M N} (b : P.Base)

/-- The affine Weyl vector $\rho_{\mathrm{aff}} = (\bar{\rho}, h^\vee, 0) \in \mathfrak{h}^*$. -/
def affineWeylVector [Finite ι] [Nonempty ι] : AffineWeight M :=
  ⟨TauCeti.weylVector P b, b.dualCoxeterNumber, 0⟩

lemma affineWeylVector_def [Finite ι] [Nonempty ι] :
    affineWeylVector b = ⟨TauCeti.weylVector P b, b.dualCoxeterNumber, 0⟩ := by rfl

@[simp] lemma affineWeylVector_finitePart [Finite ι] [Nonempty ι] :
    (affineWeylVector b).finitePart = TauCeti.weylVector P b := by rfl

@[simp] lemma affineWeylVector_level [Finite ι] [Nonempty ι] :
    (affineWeylVector b).level = b.dualCoxeterNumber := by rfl

@[simp] lemma affineWeylVector_nullCoord [Finite ι] [Nonempty ι] :
    (affineWeylVector b).nullCoord = 0 := by rfl

/-- The affine Weyl vector pairs to $1$ with every affine simple coroot $\alpha_j^\vee$. -/
@[simp]
theorem affineCorootPairing_affineWeylVector [Finite ι] [Nonempty ι] [P.IsCrystallographic]
    [P.IsReduced] (j : Option b.support) :
    affineCorootPairing b j (affineWeylVector b) = 1 := by
  cases j with
  | some i => simp [affineWeylVector_def, TauCeti.coroot'_weylVector P b i.property]
  | none =>
    simp only [affineCorootPairing_none, affineWeylVector_level, affineWeylVector_finitePart]
    rw [TauCeti.coroot'_weylVector_eq_height_flip P b b.highestRoot, b.dualCoxeterNumber_def]
    push_cast; ring

/-- Predicate asserting that $\Lambda \in \mathfrak{h}^*$ is an integrable dominant affine weight
of integer level $k \ge 0$ normalized to null-root coordinate $0$. -/
def IsIntegrableDominantWeight [Finite ι] [Nonempty ι] (k : ℤ) (Λ : AffineWeight M) : Prop :=
  0 ≤ k ∧ Λ.level = k ∧ Λ.nullCoord = 0 ∧ Λ.finitePart ∈ finiteWeightLattice b ∧
    (∀ i : b.support, 0 ≤ P.coroot' i Λ.finitePart) ∧
    P.coroot' b.highestRoot Λ.finitePart ≤ (k : ℚ)

theorem isIntegrableDominantWeight_def [Finite ι] [Nonempty ι] (k : ℤ) (Λ : AffineWeight M) :
    IsIntegrableDominantWeight b k Λ ↔
      0 ≤ k ∧ Λ.level = k ∧ Λ.nullCoord = 0 ∧ Λ.finitePart ∈ finiteWeightLattice b ∧
        (∀ i : b.support, 0 ≤ P.coroot' i Λ.finitePart) ∧
        P.coroot' b.highestRoot Λ.finitePart ≤ (k : ℚ) := by rfl

/-- Characterization of `IsIntegrableDominantWeight b k Λ` via nonnegativity of all affine
Dynkin labels $\langle \Lambda, \alpha_j^\vee \rangle \ge 0$. -/
theorem isIntegrableDominantWeight_iff_affineCorootPairing [Finite ι] [Nonempty ι]
    (k : ℤ) (Λ : AffineWeight M) :
    IsIntegrableDominantWeight b k Λ ↔
      0 ≤ k ∧ Λ.level = k ∧ Λ.nullCoord = 0 ∧ Λ.finitePart ∈ finiteWeightLattice b ∧
        (∀ j : Option b.support, 0 ≤ affineCorootPairing b j Λ) := by
  rw [isIntegrableDominantWeight_def]
  refine ⟨fun ⟨hk, hlev, hnull, hwt, hdom, htop⟩ ↦ ⟨hk, hlev, hnull, hwt, fun j ↦ ?_⟩,
    fun ⟨hk, hlev, hnull, hwt, hall⟩ ↦ ⟨hk, hlev, hnull, hwt, fun i ↦ ?_, ?_⟩⟩
  · cases j with
    | none =>
      rw [affineCorootPairing_none]
      linarith [show (Λ.level : ℚ) = (k : ℚ) by exact_mod_cast hlev]
    | some i => rw [affineCorootPairing_some]; exact hdom i
  · simpa only [affineCorootPairing_some] using hall (some i)
  · have h0 := hall none
    simp only [affineCorootPairing_none, hlev, sub_nonneg] at h0; exact h0

/-- At level $k = 0$, the zero weight $0 = (0, 0, 0)$ is the unique integrable dominant weight. -/
theorem isIntegrableDominantWeight_level_zero_iff [Finite ι] [Nonempty ι] [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (Λ : AffineWeight M) :
    IsIntegrableDominantWeight b 0 Λ ↔ Λ = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨_, hlev, hnull, _, hdom, htop⟩ := h
    have hcor : P.coroot' b.highestRoot Λ.finitePart =
        ∑ i : b.support, (affineComarks b (some i) : ℚ) * P.coroot' i Λ.finitePart := by
      change P.toLinearMap Λ.finitePart (P.coroot b.highestRoot) =
        ∑ i : b.support, (affineComarks b (some i) : ℚ) * P.toLinearMap Λ.finitePart (P.coroot i)
      rw [coroot_highestRoot_eq_sum_affineComarks b, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, zsmul_eq_mul, mul_comm]
    rw [Int.cast_zero, hcor] at htop
    have hterm_nonneg : ∀ i ∈ Finset.univ,
        (0 : ℚ) ≤ (affineComarks b (some i) : ℚ) * P.coroot' i Λ.finitePart := fun i _ ↦
      mul_nonneg (Nat.cast_nonneg (affineComarks b (some i)).toNat |>.trans_eq (by
        exact_mod_cast Int.toNat_of_nonneg (affineComarks_pos b (some i)).le)) (hdom i)
    have hsum_zero :
        ∑ i : b.support, (affineComarks b (some i) : ℚ) * P.coroot' i Λ.finitePart = 0 :=
      le_antisymm htop (Finset.sum_nonneg hterm_nonneg)
    have hzero_each : ∀ i : b.support, P.coroot' i Λ.finitePart = 0 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero i (Finset.mem_univ i)
      have hpos : (affineComarks b (some i) : ℚ) ≠ 0 :=
        Int.cast_ne_zero.mpr (affineComarks_pos b (some i)).ne'
      exact (mul_eq_zero.mp hi).resolve_left hpos
    have hfin : Λ.finitePart = 0 := by
      rw [eq_sum_coroot'_smul_fundamentalWeight b Λ.finitePart]; simp [hzero_each]
    ext <;> simp [hfin, hlev, hnull]
  · rintro rfl; simp [isIntegrableDominantWeight_def]

/-- `affineDiagramAction b σ` preserves `IsIntegrableDominantWeight b k`. -/
theorem isIntegrableDominantWeight_affineDiagramAction [Finite ι] [Nonempty ι] [P.IsRootSystem]
    [P.IsCrystallographic] {σ : Equiv.Perm (Option b.support)}
    (hσ : σ ∈ TauCeti.matrixSymmetryGroup b.affineCartanMatrix)
    {k : ℤ} {Λ : AffineWeight M} (hΛ : IsIntegrableDominantWeight b k Λ) :
    IsIntegrableDominantWeight b k (affineDiagramAction b σ Λ) := by
  rw [isIntegrableDominantWeight_iff_affineCorootPairing] at hΛ ⊢
  obtain ⟨hk, hlev, hnull, hwt, hall⟩ := hΛ
  refine ⟨hk, by rw [affineDiagramAction_level]; exact hlev,
    by rw [affineDiagramAction_nullCoord]; exact hnull,
    affineDiagramAction_finitePart_mem_finiteWeightLattice b hσ hwt, fun j ↦ ?_⟩
  rw [affineCorootPairing_affineDiagramAction b hσ j Λ]; exact hall (σ⁻¹ j)

/-- Finiteness of the set $P_+^k$ of integrable dominant weights at any level $k \in \mathbb{Z}$. -/
theorem finite_integrableDominantWeight [Finite ι] [Nonempty ι] [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] (k : ℤ) :
    Finite {Λ : AffineWeight M // IsIntegrableDominantWeight b k Λ} := by
  by_cases hk : 0 ≤ k
  · let f : {Λ : AffineWeight M // IsIntegrableDominantWeight b k Λ} →
        (b.support → Fin (k.toNat + 1)) :=
      fun Λ i ↦
        ⟨((Λ.property.2.2.2.1 i).choose).toNat, by
          obtain ⟨z, hz⟩ := Λ.property.2.2.2.1 i
          have hchoose : (Λ.property.2.2.2.1 i).choose = z :=
            Int.cast_injective (α := ℚ) ((Λ.property.2.2.2.1 i).choose_spec.symm.trans hz)
          rw [hchoose]
          have hZ_nonneg : 0 ≤ z := by
            have hq : (0 : ℚ) ≤ (z : ℚ) := by rw [← hz]; exact Λ.property.2.2.2.2.1 i
            exact_mod_cast hq
          have hterm_nonneg : ∀ l ∈ Finset.univ,
              (0 : ℚ) ≤ (affineComarks b (some l) : ℚ) * P.coroot' l Λ.val.finitePart := fun l _ ↦
            mul_nonneg (by exact_mod_cast (affineComarks_pos b (some l)).le)
                (Λ.property.2.2.2.2.1 l)
          have hcor : P.coroot' b.highestRoot Λ.val.finitePart =
              ∑ l : b.support, (affineComarks b (some l) : ℚ) * P.coroot' l Λ.val.finitePart := by
            change P.toLinearMap Λ.val.finitePart (P.coroot b.highestRoot) =
              ∑ l : b.support,
                (affineComarks b (some l) : ℚ) * P.toLinearMap Λ.val.finitePart (P.coroot l)
            rw [coroot_highestRoot_eq_sum_affineComarks b, map_sum]
            exact Finset.sum_congr rfl fun l _ ↦ by rw [map_zsmul, zsmul_eq_mul, mul_comm]
          have hle_sum :
              (affineComarks b (some i) : ℚ) * P.coroot' i Λ.val.finitePart ≤
                P.coroot' b.highestRoot Λ.val.finitePart := by
            rw [hcor]; exact Finset.single_le_sum hterm_nonneg (Finset.mem_univ i)
          have hcom_ge : (1 : ℚ) ≤ (affineComarks b (some i) : ℚ) := by
            exact_mod_cast affineComarks_pos b (some i)
          have hle_i : P.coroot' i Λ.val.finitePart ≤ (k : ℚ) :=
            (le_mul_of_one_le_left (Λ.property.2.2.2.2.1 i) hcom_ge).trans
                (hle_sum.trans Λ.property.2.2.2.2.2)
          rw [hz] at hle_i
          have hZ_le : z ≤ k := by exact_mod_cast hle_i
          omega⟩
    refine Finite.of_injective f fun Λ₁ Λ₂ h ↦ ?_
    ext
    · rw [eq_sum_coroot'_smul_fundamentalWeight b Λ₁.val.finitePart,
        eq_sum_coroot'_smul_fundamentalWeight b Λ₂.val.finitePart]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have hi := congrArg Fin.val (congrFun h i)
      dsimp only [f] at hi
      obtain ⟨z₁, hz₁⟩ := Λ₁.property.2.2.2.1 i
      obtain ⟨z₂, hz₂⟩ := Λ₂.property.2.2.2.1 i
      have hc₁ : (Λ₁.property.2.2.2.1 i).choose = z₁ :=
        Int.cast_injective (α := ℚ) ((Λ₁.property.2.2.2.1 i).choose_spec.symm.trans hz₁)
      have hc₂ : (Λ₂.property.2.2.2.1 i).choose = z₂ :=
        Int.cast_injective (α := ℚ) ((Λ₂.property.2.2.2.1 i).choose_spec.symm.trans hz₂)
      rw [hc₁, hc₂] at hi
      have hn₁ : 0 ≤ z₁ := by
        have hq : (0 : ℚ) ≤ (z₁ : ℚ) := by rw [← hz₁]; exact Λ₁.property.2.2.2.2.1 i
        exact_mod_cast hq
      have hn₂ : 0 ≤ z₂ := by
        have hq : (0 : ℚ) ≤ (z₂ : ℚ) := by rw [← hz₂]; exact Λ₂.property.2.2.2.2.1 i
        exact_mod_cast hq
      have hZ : z₁ = z₂ := by omega
      rw [hz₁, hz₂, hZ]
    · exact Λ₁.property.2.1.trans Λ₂.property.2.1.symm
    · exact Λ₁.property.2.2.1.trans Λ₂.property.2.2.1.symm
  · have : Subsingleton {Λ : AffineWeight M // IsIntegrableDominantWeight b k Λ} :=
      ⟨fun a _ ↦ absurd a.property.1 hk⟩
    exact Finite.of_subsingleton

/-- The Kac–Peterson modular anomaly / string-function exponent
$$s_\Lambda(\lambda)
  = \frac{(\Lambda + \rho_{\mathrm{aff}} \mid \Lambda + \rho_{\mathrm{aff}})}{2(k + h^\vee)}
  - \frac{(\rho_{\mathrm{aff}} \mid \rho_{\mathrm{aff}})}{2 h^\vee}
  - \frac{(\lambda \mid \lambda)}{2k}.$$ -/
def stringExponent [Fintype ι] [Nonempty ι] (k : ℤ) (Λ lam : AffineWeight M) : ℚ :=
  affineForm b (Λ + affineWeylVector b) (Λ + affineWeylVector b) /
      (2 * ((k : ℚ) + (b.dualCoxeterNumber : ℚ))) -
    affineForm b (affineWeylVector b) (affineWeylVector b) /
      (2 * (b.dualCoxeterNumber : ℚ)) -
    affineForm b lam lam / (2 * (k : ℚ))

lemma stringExponent_def [Fintype ι] [Nonempty ι] (k : ℤ) (Λ lam : AffineWeight M) :
    stringExponent b k Λ lam =
      affineForm b (Λ + affineWeylVector b) (Λ + affineWeylVector b) /
          (2 * ((k : ℚ) + (b.dualCoxeterNumber : ℚ))) -
        affineForm b (affineWeylVector b) (affineWeylVector b) /
          (2 * (b.dualCoxeterNumber : ℚ)) -
        affineForm b lam lam / (2 * (k : ℚ)) := by rfl

@[simp]
theorem stringExponent_level_zero_zero [Fintype ι] [Nonempty ι] :
    stringExponent b 0 0 0 = 0 := by simp [stringExponent_def]

/-- Shifting $\lambda$ by $m \delta$ ($m \in \mathbb{Z}$) shifts $s_\Lambda(\lambda)$ by $-m$. -/
theorem stringExponent_add_zsmul_nullRoot [Fintype ι] [Nonempty ι] {k : ℤ} (hk : 1 ≤ k)
    {lam : AffineWeight M} (hlam : lam.level = k) (Λ : AffineWeight M) (m : ℤ) :
    stringExponent b k Λ (lam + m • nullRoot) = stringExponent b k Λ lam - (m : ℚ) := by
  have hk_ne : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  simp only [stringExponent_def, affineForm_add_zsmul_nullRoot_self b lam m, hlam]
  field_simp [hk_ne]; ring

/-- Weyl-group invariance of $s_\Lambda(\lambda)$ in the finite part of $\lambda$. -/
theorem stringExponent_weylGroup_smul [Fintype ι] [Nonempty ι] (w : P.weylGroup) (k : ℤ)
    (Λ lam : AffineWeight M) :
    stringExponent b k Λ ⟨w • lam.finitePart, lam.level, lam.nullCoord⟩ =
      stringExponent b k Λ lam := by
  simp only [stringExponent_def, affineForm_def, normalizedRootForm_weylGroup_smul]

/-- Shifting $\bar{\lambda}$ by $k \gamma_0$ ($\gamma_0 \in M_{\mathrm{long}}$) changes
$s_\Lambda(\lambda)$ by an integer. -/
theorem stringExponent_add_scaled_longRoot_sub_int [Fintype ι] [Nonempty ι] [P.IsRootSystem]
    [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible] {k : ℤ} (hk : 1 ≤ k)
    {lam : AffineWeight M} (hlam : lam.level = k ∧ lam.finitePart ∈ finiteWeightLattice b)
    (Λ : AffineWeight M) {γ₀ : M} (hγ₀ : γ₀ ∈ longRootSublattice b) :
    ∃ z : ℤ,
      stringExponent b k Λ ⟨lam.finitePart + (k • γ₀), lam.level, lam.nullCoord⟩ =
        stringExponent b k Λ lam + (z : ℚ) := by
  obtain ⟨a, ha⟩ :=
    normalizedRootForm_mem_int_of_mem_finiteWeightLattice_of_mem_longRootSublattice b hlam.2 hγ₀
  obtain ⟨c, hc⟩ := even_normalizedRootForm_of_mem_longRootSublattice b hγ₀
  refine ⟨-(a + k * c), ?_⟩
  have hk_ne : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hnorm :
      normalizedRootForm b (lam.finitePart + k • γ₀) (lam.finitePart + k • γ₀) =
        normalizedRootForm b lam.finitePart lam.finitePart +
          2 * (k : ℚ) * (a : ℚ) + 2 * (k : ℚ) ^ 2 * (c : ℚ) := by
    simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul,
      normalizedRootForm_symm b γ₀ lam.finitePart, ha, hc]
    ring
  rw [stringExponent_def, stringExponent_def]
  simp only [affineForm_def]
  rw [hnorm]
  push_cast
  field_simp [hk_ne]
  ring

end DominantAndExponent

end PaperLib.AffineKacMoody
