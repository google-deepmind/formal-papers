module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import PaperLib.LinearAlgebra.Grassmannian.FiniteCard
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.LinearAlgebra.ExteriorPower.Decomposable

/-!
# Decomposable Exterior Vectors, Wedge Annihilators, and Grassmannian Hyperplane Sections

This module develops the multilinear algebra of decomposable exterior vectors, their linear
annihilator subspaces, Grassmannian wedge-annihilation incidence, and finite-field hyperplane
intersection bounds under standard Lean axioms:

1. **Wedge annihilators and decomposable vectors (`exteriorPower.annihilatorSubspace`,
   `exteriorPower.IsDecomposable`)**:
   for an exterior vector $z \in \bigwedge^p_K V$ over a field $K$, its annihilator subspace is
   $\mathrm{Ann}(z) = \{x \in V \mid z \wedge x = 0\} \le V$, and $z$ is decomposable if $z \ne 0$
   and $z = w_0 \wedge \dots \wedge w_{p - 1}$ for some $w : \mathrm{Fin}\,p \to V$. For a pure
   wedge of linearly independent vectors, $\mathrm{Ann}(w_0 \wedge \dots \wedge w_{p - 1}) =
   \mathrm{span}_K\{w_0, \dots, w_{p - 1}\}$ has dimension $p$.
2. **Marcus's dimension bound and decomposability criteria**:
   for every nonzero $z \in \bigwedge^p_K V$ on a finite-dimensional $K$-vector space $V$,
   $\dim_K \mathrm{Ann}(z) \le p$ (`exteriorPower.finrank_annihilatorSubspace_le`), and for
   $1 \le p$, $z$ is decomposable if and only if $\dim_K \mathrm{Ann}(z) = p$
   (`exteriorPower.isDecomposable_iff_finrank_annihilatorSubspace_eq`). Consequently, in
   codimension one ($\dim_K V = p + 1$ with $1 \le p$), every nonzero $p$-vector is decomposable
   (`exteriorPower.isDecomposable_of_finrank_eq_succ`).
3. **Grassmannian wedge-annihilation incidence (`Grassmannian.WedgeAnnihilates`)**:
   an $\ell$-plane $L \in \mathrm{Gr}_K(\ell, V)$ is wedge-annihilated by $z \in \bigwedge^p_K V$
   if $z \wedge (v_0 \wedge \dots \wedge v_{\ell - 1}) = 0$ for every spanning $\ell$-tuple $v$ of
   $L$ (equivalently, for any single basis of $L$, or via `exteriorPower.wedgePairing` in
   complementary degree $p + \ell = \dim_K V$). When $z$ is decomposable, $z$ wedge-annihilates
   $L$ if and only if $L \cap \mathrm{Ann}(z) \ne \{0\}$
   (`Grassmannian.wedgeAnnihilates_iff_not_disjoint`).
4. **Nogin's Grassmannian hyperplane bound over finite fields**:
   over a finite field $K$ of size $q$ with $1 \le \ell < \dim_K V$ and $p + \ell = \dim_K V$,
   every nonzero $z \in \bigwedge^p_K V$ fails to wedge-annihilate at least $q^{\ell p}$ points of
   $\mathrm{Gr}_K(\ell, V)$ (`Grassmannian.card_not_wedgeAnnihilates_ge`), equivalently
   wedge-annihilates at most $|\mathrm{Gr}_K(\ell, V)| - q^{\ell p}$ points
   (`Grassmannian.card_wedgeAnnihilates_le`), with equality if and only if $z$ is decomposable
   (`Grassmannian.card_not_wedgeAnnihilates_eq_iff_isDecomposable`,
   `Grassmannian.card_wedgeAnnihilates_eq_iff_isDecomposable`). Concrete positive and negative
   witnesses are exhibited on $\bigwedge^2 \mathbb{F}_2^4$.

## Main declarations

* `exteriorPower.annihilatorSubspace`, `exteriorPower.IsDecomposable`,
  `exteriorPower.annihilatorSubspace_ιMulti_eq_span`,
  `exteriorPower.finrank_annihilatorSubspace_of_isDecomposable`
* `exteriorPower.finrank_annihilatorSubspace_le`,
  `exteriorPower.isDecomposable_iff_finrank_annihilatorSubspace_eq`,
  `exteriorPower.isDecomposable_of_finrank_eq_succ`
* `Grassmannian.WedgeAnnihilates`, `Grassmannian.wedgeAnnihilates_iff_of_basis`,
  `Grassmannian.wedgeAnnihilates_iff_not_disjoint`,
  `Grassmannian.wedgeAnnihilates_iff_wedgePairing_eq_zero_of_basis`,
  `Grassmannian.wedgeAnnihilates_toPerfPair_symm_iff_of_basis`
* `Grassmannian.card_not_wedgeAnnihilates_ge`,
  `Grassmannian.card_wedgeAnnihilates_le`,
  `Grassmannian.card_not_wedgeAnnihilates_eq_iff_isDecomposable`,
  `Grassmannian.card_wedgeAnnihilates_eq_iff_isDecomposable`
* `exteriorPower.stdDecomposable24`, `exteriorPower.stdIndecomposable24`,
  `Grassmannian.card_not_wedgeAnnihilates_stdDecomposable24_zmod_two`,
  `Grassmannian.card_not_wedgeAnnihilates_stdIndecomposable24_zmod_two_gt`

## References

* Mrinmoy Datta, Tiasa Dutta, Trygve Johnsen, *Towards the characterization of minimum weight
  codewords of Schubert codes*, arXiv:2603.14247 (2026) (source licensed under CC BY 4.0).
-/

public section

section DecomposableExteriorVectors

namespace exteriorPower

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

private lemma coe_oneEquiv_symm (x : V) :
    ((oneEquiv K V).symm x : ExteriorAlgebra K V) = ExteriorAlgebra.ι K x := by
  rw [oneEquiv_symm_apply, ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]
  simp

private lemma coe_mul_ι_eq_neg_one_pow_smul {p : ℕ} (z : ⋀[K]^p V) (x : V) :
    (z : ExteriorAlgebra K V) * ExteriorAlgebra.ι K x =
      (-1 : K) ^ p • (ExteriorAlgebra.ι K x * (z : ExteriorAlgebra K V)) := by
  have hz : z ∈ Submodule.span K (Set.range (ιMulti K p)) := by
    rw [ιMulti_span]
    trivial
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u, rfl⟩ := hy
    have h1 : ExteriorAlgebra.ι K x = ExteriorAlgebra.ιMulti K 1 (fun _ ↦ x) := by
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      simp
    rw [ιMulti_apply_coe, h1, TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul,
      one_mul]
  | zero => simp
  | add a b _ _ ha hb =>
    rw [Submodule.coe_add, add_mul, mul_add, smul_add, ha, hb]
  | smul c a _ ha =>
    rw [SetLike.val_smul, smul_mul_assoc, ha, mul_smul_comm, smul_comm]

/-- The wedge annihilator subspace $\{x \in V \mid z \wedge x = 0\} \le V$ of an exterior vector
$z \in \bigwedge^p_K V$, defined as the kernel of right exterior multiplication by $z$. -/
noncomputable def annihilatorSubspace {p : ℕ} (z : ⋀[K]^p V) : Submodule K V :=
  LinearMap.ker ((wedge K V p 1 z).comp (oneEquiv K V).symm.toLinearMap)

/-- Definitional unfolding of `exteriorPower.annihilatorSubspace`. -/
theorem annihilatorSubspace_def {p : ℕ} (z : ⋀[K]^p V) :
    annihilatorSubspace z =
      LinearMap.ker ((wedge K V p 1 z).comp (oneEquiv K V).symm.toLinearMap) := by
  rfl

/-- A vector $x \in V$ lies in `exteriorPower.annihilatorSubspace` of $z$ if and only if
$z \wedge x = 0$ in $\bigwedge^{p + 1}_K V$. -/
@[simp, grind =]
theorem mem_annihilatorSubspace_iff {p : ℕ} {z : ⋀[K]^p V} {x : V} :
    x ∈ annihilatorSubspace z ↔ wedge K V p 1 z ((oneEquiv K V).symm x) = 0 := by
  rfl

/-- Right-multiplication characterization of `exteriorPower.annihilatorSubspace` inside
`ExteriorAlgebra K V`: $x \in \mathrm{Ann}(z)$ if and only if $z \cdot \iota(x) = 0$. -/
theorem mem_annihilatorSubspace_iff_mul_ι_eq_zero {p : ℕ} {z : ⋀[K]^p V} {x : V} :
    x ∈ annihilatorSubspace z ↔ (z : ExteriorAlgebra K V) * ExteriorAlgebra.ι K x = 0 := by
  rw [mem_annihilatorSubspace_iff, ← Subtype.coe_inj, ZeroMemClass.coe_zero, coe_wedge,
    coe_oneEquiv_symm]

/-- Left-multiplication characterization of `exteriorPower.annihilatorSubspace` inside
`ExteriorAlgebra K V`: $x \in \mathrm{Ann}(z)$ if and only if $\iota(x) \cdot z = 0$. -/
theorem mem_annihilatorSubspace_iff_ι_mul_eq_zero {p : ℕ} {z : ⋀[K]^p V} {x : V} :
    x ∈ annihilatorSubspace z ↔ ExteriorAlgebra.ι K x * (z : ExteriorAlgebra K V) = 0 := by
  have hpow : (-1 : K) ^ p ≠ 0 := pow_ne_zero p (neg_ne_zero.mpr one_ne_zero)
  rw [mem_annihilatorSubspace_iff_mul_ι_eq_zero, coe_mul_ι_eq_neg_one_pow_smul,
    smul_eq_zero, or_iff_right hpow]

/-- The zero exterior vector annihilates every vector in $V$. -/
@[simp]
theorem annihilatorSubspace_zero (p : ℕ) :
    annihilatorSubspace (0 : ⋀[K]^p V) = ⊤ := by
  ext x
  simp

/-- Scaling $z \in \bigwedge^p_K V$ by a nonzero scalar $c \in K^\times$ leaves
`exteriorPower.annihilatorSubspace` unchanged. -/
theorem annihilatorSubspace_smul {p : ℕ} {c : K} (hc : c ≠ 0) (z : ⋀[K]^p V) :
    annihilatorSubspace (c • z) = annihilatorSubspace z := by
  ext x
  simp [hc]

/-- Equivariance of `exteriorPower.annihilatorSubspace` under a $K$-linear equivalence
$e : V \simeq_K W$. -/
theorem annihilatorSubspace_mapEquiv {p : ℕ} (e : V ≃ₗ[K] W) (z : ⋀[K]^p V) :
    annihilatorSubspace (e.exteriorPower p z) =
      (annihilatorSubspace z).map e.toLinearMap := by
  ext y
  rw [mem_annihilatorSubspace_iff, Submodule.mem_map]
  have hy : (oneEquiv K W).symm y = map 1 e.toLinearMap ((oneEquiv K V).symm (e.symm y)) := by
    rw [oneEquiv_symm_apply, oneEquiv_symm_apply, map_apply_ιMulti]
    congr 1
    ext i
    simp
  have hzero : wedge K W p 1 (e.exteriorPower p z) ((oneEquiv K W).symm y) = 0 ↔
      e.symm y ∈ annihilatorSubspace z := by
    change wedge K W p 1 (map p e.toLinearMap z) ((oneEquiv K W).symm y) = 0 ↔ _
    rw [hy, wedge_map_apply]
    refine ⟨fun h ↦ (map_injective_field e.injective) (h.trans (map_zero _).symm), fun h ↦ ?_⟩
    rw [mem_annihilatorSubspace_iff.mp h, map_zero]
  rw [hzero]
  refine ⟨fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  simpa using hx

/-- An exterior vector $z \in \bigwedge^p_K V$ is decomposable (a nonzero pure $p$-blade) if
$z \ne 0$ and $z = w_0 \wedge \dots \wedge w_{p - 1}$ for some $w : \mathrm{Fin}\,p \to V$. -/
def IsDecomposable {p : ℕ} (z : ⋀[K]^p V) : Prop :=
  z ≠ 0 ∧ ∃ w : Fin p → V, ιMulti K p w = z

/-- Definitional unfolding of `exteriorPower.IsDecomposable`. -/
theorem isDecomposable_def {p : ℕ} (z : ⋀[K]^p V) :
    IsDecomposable z = (z ≠ 0 ∧ ∃ w : Fin p → V, ιMulti K p w = z) := by
  rfl

/-- Unfolding characterization of `exteriorPower.IsDecomposable`. -/
@[simp, grind =]
theorem isDecomposable_iff {p : ℕ} {z : ⋀[K]^p V} :
    IsDecomposable z ↔ z ≠ 0 ∧ ∃ w : Fin p → V, ιMulti K p w = z := by
  rfl

/-- Every decomposable exterior vector is nonzero. -/
theorem IsDecomposable.ne_zero {p : ℕ} {z : ⋀[K]^p V} (hz : IsDecomposable z) : z ≠ 0 :=
  hz.1

/-- The zero exterior vector is not decomposable. -/
theorem not_isDecomposable_zero (p : ℕ) : ¬ IsDecomposable (0 : ⋀[K]^p V) :=
  fun h ↦ h.1 rfl

/-- A pure exterior product $\iota\mathrm{Multi}_K(p, w)$ is decomposable if and only if $w$ is
$K$-linearly independent. -/
theorem isDecomposable_ιMulti_iff {p : ℕ} {w : Fin p → V} :
    IsDecomposable (ιMulti K p w) ↔ LinearIndependent K w :=
  ⟨fun h ↦ (ιMulti_ne_zero_iff w).mp h.1, fun hw ↦ ⟨(ιMulti_ne_zero_iff w).mpr hw, w, rfl⟩⟩

/-- For any $K$-linearly independent tuple $w : \mathrm{Fin}\,p \to V$, the pure wedge
$\iota\mathrm{Multi}_K(p, w)$ is decomposable. -/
theorem isDecomposable_ιMulti_of_linearIndependent {p : ℕ} {w : Fin p → V}
    (hw : LinearIndependent K w) : IsDecomposable (ιMulti K p w) :=
  isDecomposable_ιMulti_iff.mpr hw

/-- Every decomposable exterior vector $z \in \bigwedge^p_K V$ is the pure wedge of a
$K$-linearly independent $p$-tuple. -/
theorem IsDecomposable.exists_linearIndependent {p : ℕ} {z : ⋀[K]^p V}
    (hz : IsDecomposable z) :
    ∃ w : Fin p → V, LinearIndependent K w ∧ ιMulti K p w = z := by
  obtain ⟨hne, w, rfl⟩ := hz
  exact ⟨w, (ιMulti_ne_zero_iff w).mp hne, rfl⟩

/-- In positive degree $1 \le p$, scaling a decomposable vector by a nonzero scalar preserves
`exteriorPower.IsDecomposable`. -/
theorem IsDecomposable.smul {p : ℕ} (hp : 1 ≤ p) {z : ⋀[K]^p V} (hz : IsDecomposable z)
    {c : K} (hc : c ≠ 0) : IsDecomposable (c • z) := by
  obtain ⟨hne, w, rfl⟩ := hz
  refine ⟨smul_ne_zero hc hne, Function.update w ⟨0, hp⟩ (c • w ⟨0, hp⟩), ?_⟩
  rw [(ιMulti K p).map_update_smul, Function.update_eq_self]

/-- In positive degree $1 \le p$, a nonzero scalar multiple $c \cdot z$ is decomposable if and
only if $z$ is decomposable. -/
theorem isDecomposable_smul_iff {p : ℕ} (hp : 1 ≤ p) {c : K} (hc : c ≠ 0) {z : ⋀[K]^p V} :
    IsDecomposable (c • z) ↔ IsDecomposable z :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using h.smul hp (inv_ne_zero hc),
    fun h ↦ h.smul hp hc⟩

/-- Pushing forward a decomposable vector along an injective $K$-linear map preserves
`exteriorPower.IsDecomposable`. -/
theorem IsDecomposable.map_injective {p : ℕ} {z : ⋀[K]^p V} (hz : IsDecomposable z)
    (f : V →ₗ[K] W) (hf : Function.Injective f) :
    IsDecomposable (map p f z) := by
  obtain ⟨w, hw, rfl⟩ := hz.exists_linearIndependent
  rw [map_apply_ιMulti]
  exact isDecomposable_ιMulti_of_linearIndependent (hw.map' f (LinearMap.ker_eq_bot.mpr hf))

/-- A $K$-linear equivalence $e : V \simeq_K W$ preserves and reflects
`exteriorPower.IsDecomposable`. -/
theorem isDecomposable_mapEquiv_iff {p : ℕ} (e : V ≃ₗ[K] W) {z : ⋀[K]^p V} :
    IsDecomposable (e.exteriorPower p z) ↔ IsDecomposable z := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_injective e.toLinearMap e.injective⟩
  have h' : IsDecomposable ((e.exteriorPower p).symm (e.exteriorPower p z)) :=
    h.map_injective e.symm.toLinearMap e.symm.injective
  rwa [LinearEquiv.symm_apply_apply] at h'

/-- For a $K$-linearly independent family $w : \mathrm{Fin}\,p \to V$, the wedge annihilator
subspace of $\iota\mathrm{Multi}_K(p, w)$ equals $\mathrm{span}_K(\mathrm{range}\,w)$. -/
theorem annihilatorSubspace_ιMulti_eq_span {p : ℕ} {w : Fin p → V}
    (hw : LinearIndependent K w) :
    annihilatorSubspace (ιMulti K p w) = Submodule.span K (Set.range w) := by
  ext x
  rw [mem_annihilatorSubspace_iff_ι_mul_eq_zero,
    ← TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hw]

/-- For every decomposable $p$-vector $z \in \bigwedge^p_K V$, the dimension of
`exteriorPower.annihilatorSubspace` is $p$. -/
theorem finrank_annihilatorSubspace_of_isDecomposable {p : ℕ} {z : ⋀[K]^p V}
    (hz : IsDecomposable z) :
    Module.finrank K (annihilatorSubspace z) = p := by
  obtain ⟨w, hw, rfl⟩ := hz.exists_linearIndependent
  rw [annihilatorSubspace_ιMulti_eq_span hw, finrank_span_eq_card hw, Fintype.card_fin]

private lemma mem_powersetCard_of_repr_ne_zero {r k p : ℕ}
    (b : Module.Basis (Fin (r + k)) K V) {z : ⋀[K]^p V}
    (hb : ∀ j : Fin r, b (Fin.castAdd k j) ∈ annihilatorSubspace z)
    {s₀ : Set.powersetCard (Fin (r + k)) p} (hs₀ : (b.exteriorPower p).repr z s₀ ≠ 0)
    (j : Fin r) :
    Fin.castAdd k j ∈ s₀.val := by
  by_contra hj
  exact hs₀ (basis_repr_eq_zero_of_mul_ι_eq_zero b z
    (mem_annihilatorSubspace_iff_mul_ι_eq_zero.mp (hb j)) hj)

private noncomputable def complExtendedBasis [FiniteDimensional K V] {p : ℕ} (z : ⋀[K]^p V) :
    Σ k : ℕ,
      {b : Module.Basis (Fin (Module.finrank K (annihilatorSubspace z) + k)) K V //
        ∀ j : Fin (Module.finrank K (annihilatorSubspace z)),
          b (Fin.castAdd k j) ∈ annihilatorSubspace z} := by
  let A := annihilatorSubspace z
  let C := Classical.choose (Submodule.exists_isCompl A)
  have hAC : IsCompl A C := Classical.choose_spec (Submodule.exists_isCompl A)
  let r := Module.finrank K A
  let k := Module.finrank K C
  let bA : Module.Basis (Fin r) K A := Module.finBasisOfFinrankEq K A rfl
  let bC : Module.Basis (Fin k) K C := Module.finBasisOfFinrankEq K C rfl
  let b : Module.Basis (Fin (r + k)) K V :=
    ((bA.prod bC).map (Submodule.prodEquivOfIsCompl A C hAC)).reindex finSumFinEquiv
  refine ⟨k, b, fun j ↦ ?_⟩
  have hsymm : finSumFinEquiv.symm (Fin.castAdd k j) = Sum.inl j :=
    finSumFinEquiv.symm_apply_eq.mpr rfl
  have hb_eq : b (Fin.castAdd k j) = (bA j : V) := by
    simp [b, hsymm]
  rw [hb_eq]
  exact (bA j).property

/-- For every nonzero exterior vector $z \in \bigwedge^p_K V$ over a finite-dimensional
$K$-vector space $V$, the dimension of its wedge annihilator subspace satisfies
$\dim_K \mathrm{Ann}(z) \le p$. -/
theorem finrank_annihilatorSubspace_le [FiniteDimensional K V] {p : ℕ} {z : ⋀[K]^p V}
    (hz : z ≠ 0) :
    Module.finrank K (annihilatorSubspace z) ≤ p := by
  obtain ⟨k, b, hb⟩ := complExtendedBasis z
  have hrepr_ne : (b.exteriorPower p).repr z ≠ 0 :=
    fun h ↦ hz ((LinearEquiv.map_eq_zero_iff (b.exteriorPower p).repr).mp h)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, (b.exteriorPower p).repr z s₀ ≠ 0 := by
    by_contra! hall
    exact hrepr_ne (Finsupp.ext hall)
  have hsub :
      (Finset.univ : Finset (Fin (Module.finrank K (annihilatorSubspace z)))).map
        (Fin.castAddEmb k) ⊆ s₀.val := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩
    exact mem_powersetCard_of_repr_ne_zero b hb hs₀ j
  have hcard_s₀ : s₀.val.card = p := s₀.property
  calc Module.finrank K (annihilatorSubspace z)
      = ((Finset.univ : Finset (Fin (Module.finrank K (annihilatorSubspace z)))).map
          (Fin.castAddEmb k)).card := by simp
    _ ≤ s₀.val.card := Finset.card_le_card hsub
    _ = p := hcard_s₀

/-- **Marcus's Decomposability Criterion**: in positive degree $1 \le p$ over a
finite-dimensional $K$-vector space $V$, a nonzero exterior vector $z \in \bigwedge^p_K V$ is
decomposable if and only if $\dim_K \mathrm{Ann}(z) = p$. -/
theorem isDecomposable_iff_finrank_annihilatorSubspace_eq [FiniteDimensional K V] {p : ℕ}
    (hp : 1 ≤ p) {z : ⋀[K]^p V} (hz : z ≠ 0) :
    IsDecomposable z ↔ Module.finrank K (annihilatorSubspace z) = p := by
  refine ⟨finrank_annihilatorSubspace_of_isDecomposable, fun hr ↦ ?_⟩
  obtain ⟨k, b, hb⟩ := complExtendedBasis z
  let r := Module.finrank K (annihilatorSubspace z)
  have hs_top_card :
      ((Finset.univ : Finset (Fin r)).map (Fin.castAddEmb k)).card = p := by
    simpa [r] using hr
  set s_top : Set.powersetCard (Fin (r + k)) p :=
    ⟨(Finset.univ : Finset (Fin r)).map (Fin.castAddEmb k), hs_top_card⟩
  have heq_s_top : ∀ s : Set.powersetCard (Fin (r + k)) p,
      (b.exteriorPower p).repr z s ≠ 0 → s = s_top := by
    intro s hs
    ext x
    have hsub : s_top.val ⊆ s.val := by
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨j, _, rfl⟩
      exact mem_powersetCard_of_repr_ne_zero b hb hs j
    have hs_card : s.val.card = p := s.property
    have heq_val : s_top.val = s.val :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hs_card, hs_top_card])
    rw [heq_val]
  have hz_eq : z = (b.exteriorPower p).repr z s_top • b.exteriorPower p s_top := by
    classical
    conv_lhs => rw [← (b.exteriorPower p).sum_repr z]
    rw [Finset.sum_eq_single s_top]
    · intro s _ hs_ne
      have hzero : (b.exteriorPower p).repr z s = 0 := by
        by_contra hne
        exact hs_ne (heq_s_top s hne)
      rw [hzero, zero_smul]
    · simp
  have hc_ne : (b.exteriorPower p).repr z s_top ≠ 0 := by
    intro hc
    rw [hc, zero_smul] at hz_eq
    exact hz hz_eq
  rw [hz_eq, basis_apply]
  set w₀ : Fin p → V := b ∘ Set.powersetCard.ofFinEmbEquiv.symm s_top
  change IsDecomposable ((b.exteriorPower p).repr z s_top • ιMulti K p w₀)
  have hw₀_ne : ιMulti K p w₀ ≠ 0 := by
    intro hw₀
    rw [basis_apply] at hz_eq
    change z = (b.exteriorPower p).repr z s_top • ιMulti K p w₀ at hz_eq
    rw [hw₀, smul_zero] at hz_eq
    exact hz hz_eq
  exact IsDecomposable.smul hp ⟨hw₀_ne, w₀, rfl⟩ hc_ne

/-- **Codimension-One Decomposability**: in positive degree $1 \le p$, if $\dim_K V = p + 1$,
then every nonzero exterior vector $z \in \bigwedge^p_K V$ is decomposable. -/
theorem isDecomposable_of_finrank_eq_succ [FiniteDimensional K V] {p : ℕ} (hp : 1 ≤ p)
    (hV : Module.finrank K V = p + 1) {z : ⋀[K]^p V} (hz : z ≠ 0) :
    IsDecomposable z := by
  let f : V →ₗ[K] ⋀[K]^(p + 1) V := (wedge K V p 1 z).comp (oneEquiv K V).symm.toLinearMap
  have hker : LinearMap.ker f = annihilatorSubspace z := rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hker, hV] at hrn
  have hrange : Module.finrank K (LinearMap.range f) ≤ 1 := by
    calc Module.finrank K (LinearMap.range f)
        ≤ Module.finrank K (⋀[K]^(p + 1) V) := Submodule.finrank_le _
      _ = (Module.finrank K V).choose (p + 1) := finrank_eq (R := K) (M := V) (p + 1)
      _ = 1 := by rw [hV, Nat.choose_self]
  have hle := finrank_annihilatorSubspace_le hz
  exact (isDecomposable_iff_finrank_annihilatorSubspace_eq hp hz).mpr (by omega)

/-- For a volume trivialization $\mathrm{vol} : \bigwedge^{\dim_K V}_K V \simeq_K K$ and
complementary degrees $p + \ell = \dim_K V$, `exteriorPower.wedgePairing` vanishes on $(z, y)$
if and only if $z \wedge y = 0$. -/
theorem wedgePairing_eq_zero_iff {p ℓ : ℕ}
    (vol : ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K) (hpℓ : p + ℓ = Module.finrank K V)
    (z : ⋀[K]^p V) (y : ⋀[K]^ℓ V) :
    wedgePairing vol hpℓ z y = 0 ↔ wedge K V p ℓ z y = 0 := by
  have key : ∀ {d : ℕ} (h : p + ℓ = d) (v : ⋀[K]^d V ≃ₗ[K] K) (w : ⋀[K]^(p + ℓ) V),
      (wedge K V p ℓ).compr₂ (h ▸ v.toLinearMap) z y = 0 ↔ wedge K V p ℓ z y = 0 := by
    rintro d rfl v _
    exact v.map_eq_zero_iff
  exact key hpℓ vol (wedge K V p ℓ z y)

end exteriorPower

end DecomposableExteriorVectors

section GrassmannianWedgeIncidence

namespace Grassmannian

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- An exterior vector $z \in \bigwedge^p_K V$ wedge-annihilates an $\ell$-plane
$L \in \mathrm{Gr}_K(\ell, V)$ if $z \wedge (v_0 \wedge \dots \wedge v_{\ell - 1}) = 0$ for every
spanning $\ell$-tuple $v : \mathrm{Fin}\,\ell \to V$ of $L$. -/
def WedgeAnnihilates {p ℓ : ℕ} (z : ⋀[K]^p V) (L : Grassmannian K ℓ V) : Prop :=
  ∀ v : Fin ℓ → V, Submodule.span K (Set.range v) = L.submodule →
    exteriorPower.wedge K V p ℓ z (exteriorPower.ιMulti K ℓ v) = 0

/-- Definitional unfolding of `Grassmannian.WedgeAnnihilates`. -/
theorem wedgeAnnihilates_def {p ℓ : ℕ} (z : ⋀[K]^p V) (L : Grassmannian K ℓ V) :
    WedgeAnnihilates z L =
      (∀ v : Fin ℓ → V, Submodule.span K (Set.range v) = L.submodule →
        exteriorPower.wedge K V p ℓ z (exteriorPower.ιMulti K ℓ v) = 0) := by
  rfl

/-- Unfolding characterization of `Grassmannian.WedgeAnnihilates`. -/
@[simp, grind =]
theorem wedgeAnnihilates_iff {p ℓ : ℕ} {z : ⋀[K]^p V} {L : Grassmannian K ℓ V} :
    WedgeAnnihilates z L ↔
      ∀ v : Fin ℓ → V, Submodule.span K (Set.range v) = L.submodule →
        exteriorPower.wedge K V p ℓ z (exteriorPower.ιMulti K ℓ v) = 0 := by
  rfl

/-- The zero exterior vector wedge-annihilates every $\ell$-plane $L \in \mathrm{Gr}_K(\ell, V)$. -/
theorem wedgeAnnihilates_zero {p ℓ : ℕ} (L : Grassmannian K ℓ V) :
    WedgeAnnihilates (0 : ⋀[K]^p V) L := by
  simp

private lemma span_range_subtype_comp_basis {ℓ : ℕ} {U : Submodule K V}
    (bU : Module.Basis (Fin ℓ) K U) :
    Submodule.span K (Set.range (U.subtype ∘ bU)) = U := by
  rw [Set.range_comp, ← Submodule.map_span, bU.span_eq, Submodule.map_top,
    Submodule.range_subtype]

private lemma top_exteriorPower_eq_smul_ιMulti {m : ℕ} {U : Type*} [AddCommGroup U] [Module K U]
    (bU : Module.Basis (Fin m) K U) (x : ⋀[K]^m U) :
    ∃ d : K, x = d • exteriorPower.ιMulti K m bU := by
  set s₀ : Set.powersetCard (Fin m) m := ⟨Finset.univ, by simp⟩
  have huniq : ∀ s : Set.powersetCard (Fin m) m, s = s₀ := fun s ↦ by
    ext i
    rw [Finset.eq_univ_of_card s.val (s.property.trans (by simp))]
  have hemb : ⇑(Set.powersetCard.ofFinEmbEquiv.symm s₀) = id := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
    exact (Finset.orderEmbOfFin_unique (by simp) (fun _ ↦ Finset.mem_univ _) strictMono_id).symm
  have hb₀ : bU.exteriorPower m s₀ = exteriorPower.ιMulti K m bU := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, hemb]
    rfl
  refine ⟨(bU.exteriorPower m).repr x s₀, ?_⟩
  classical
  conv_lhs => rw [← (bU.exteriorPower m).sum_repr x]
  rw [Finset.sum_eq_single s₀ (fun s _ hs ↦ absurd (huniq s) hs) (by simp), hb₀]

private lemma ιMulti_mem_submodule_eq_smul_basis {ℓ : ℕ} {U : Submodule K V}
    (bU : Module.Basis (Fin ℓ) K U) {v : Fin ℓ → V} (hv : ∀ i, v i ∈ U) :
    ∃ d : K, exteriorPower.ιMulti K ℓ v = d • exteriorPower.ιMulti K ℓ (U.subtype ∘ bU) := by
  let v' : Fin ℓ → U := fun i ↦ ⟨v i, hv i⟩
  obtain ⟨d, hd⟩ := top_exteriorPower_eq_smul_ιMulti bU (exteriorPower.ιMulti K ℓ v')
  refine ⟨d, ?_⟩
  change exteriorPower.ιMulti K ℓ (U.subtype ∘ v') = _
  rw [← exteriorPower.map_apply_ιMulti, hd, map_smul, exteriorPower.map_apply_ιMulti]

/-- Given any basis $b_L : \mathrm{Fin}\,\ell \to L$ of $L \in \mathrm{Gr}_K(\ell, V)$, an
exterior vector $z \in \bigwedge^p_K V$ wedge-annihilates $L$ if and only if
$z \wedge (b_{L, 0} \wedge \dots \wedge b_{L, \ell - 1}) = 0$. -/
theorem wedgeAnnihilates_iff_of_basis {p ℓ : ℕ} {z : ⋀[K]^p V} {L : Grassmannian K ℓ V}
    (bL : Module.Basis (Fin ℓ) K L.submodule) :
    WedgeAnnihilates z L ↔
      exteriorPower.wedge K V p ℓ z (exteriorPower.ιMulti K ℓ (L.submodule.subtype ∘ bL)) =
        0 := by
  refine ⟨fun h ↦ h _ (span_range_subtype_comp_basis bL), fun hb v hv ↦ ?_⟩
  have hv_mem : ∀ i, v i ∈ L.submodule := fun i ↦ by
    rw [← hv]
    exact Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨d, hd⟩ := ιMulti_mem_submodule_eq_smul_basis bL hv_mem
  rw [hd, map_smul, hb, smul_zero]

/-- Scaling $z \in \bigwedge^p_K V$ by a nonzero scalar $c \in K^\times$ preserves and reflects
`Grassmannian.WedgeAnnihilates`. -/
theorem wedgeAnnihilates_smul_iff {p ℓ : ℕ} {c : K} (hc : c ≠ 0) {z : ⋀[K]^p V}
    {L : Grassmannian K ℓ V} :
    WedgeAnnihilates (c • z) L ↔ WedgeAnnihilates z L := by
  let bL := Module.finBasisOfFinrankEq K L.submodule L.finrank_submodule
  rw [wedgeAnnihilates_iff_of_basis bL, wedgeAnnihilates_iff_of_basis bL, map_smul,
    LinearMap.smul_apply, smul_eq_zero, or_iff_right hc]

/-- Equivariance of `Grassmannian.WedgeAnnihilates` under a $K$-linear equivalence
$e : V \simeq_K W$. -/
theorem wedgeAnnihilates_mapEquiv_iff {p ℓ : ℕ} (e : V ≃ₗ[K] W) {z : ⋀[K]^p V}
    {L : Grassmannian K ℓ V} :
    WedgeAnnihilates (e.exteriorPower p z) (mapEquiv e L) ↔ WedgeAnnihilates z L := by
  let bL := Module.finBasisOfFinrankEq K L.submodule L.finrank_submodule
  let eSub : L.submodule ≃ₗ[K] (mapEquiv e L).submodule :=
    L.submodule.equivMapOfInjective e.toLinearMap e.injective
  let bL' : Module.Basis (Fin ℓ) K (mapEquiv e L).submodule := bL.map eSub
  rw [wedgeAnnihilates_iff_of_basis bL', wedgeAnnihilates_iff_of_basis bL]
  have hcomp : (mapEquiv e L).submodule.subtype ∘ bL' =
      e.toLinearMap ∘ (L.submodule.subtype ∘ bL) := by
    ext i
    rfl
  change exteriorPower.wedge K W p ℓ (exteriorPower.map p e.toLinearMap z)
    (exteriorPower.ιMulti K ℓ ((mapEquiv e L).submodule.subtype ∘ bL')) = 0 ↔ _
  rw [hcomp, ← exteriorPower.map_apply_ιMulti e.toLinearMap, exteriorPower.wedge_map_apply]
  refine ⟨fun h ↦ (exteriorPower.map_injective_field e.injective) (h.trans (map_zero _).symm),
    fun h ↦ by rw [h, map_zero]⟩

private lemma linearIndependent_append_iff_disjoint {p ℓ : ℕ} {w : Fin p → V} {u : Fin ℓ → V}
    (hw : LinearIndependent K w) (hu : LinearIndependent K u) :
    LinearIndependent K (Fin.append w u) ↔
      Disjoint (Submodule.span K (Set.range w)) (Submodule.span K (Set.range u)) := by
  rw [Fintype.linearIndependent_iff, Submodule.disjoint_def]
  refine ⟨fun hli x hxw hxu ↦ ?_, fun hdisj g hg ↦ ?_⟩
  · rw [Submodule.mem_span_range_iff_exists_fun] at hxw hxu
    obtain ⟨a, rfl⟩ := hxw
    obtain ⟨b, hb⟩ := hxu
    have hsum : ∑ i : Fin (p + ℓ), Fin.append a (-b) i • Fin.append w u i = 0 := by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib,
        hb, add_neg_cancel]
    have ha : ∀ i : Fin p, a i = 0 := fun i ↦ by
      simpa using hli (Fin.append a (-b)) hsum (Fin.castAdd ℓ i)
    simp [ha]
  · rw [Fin.sum_univ_add] at hg
    simp only [Fin.append_left, Fin.append_right] at hg
    have hmem_w : (∑ i : Fin p, g (Fin.castAdd ℓ i) • w i) ∈
        Submodule.span K (Set.range w) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self i))
    have hmem_u : (∑ i : Fin p, g (Fin.castAdd ℓ i) • w i) ∈
        Submodule.span K (Set.range u) := by
      have heq : (∑ i : Fin p, g (Fin.castAdd ℓ i) • w i) =
          -(∑ j : Fin ℓ, g (Fin.natAdd p j) • u j) := eq_neg_of_add_eq_zero_left hg
      rw [heq]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self j)))
    have hw0 : ∑ i : Fin p, g (Fin.castAdd ℓ i) • w i = 0 := hdisj _ hmem_w hmem_u
    have hu0 : ∑ j : Fin ℓ, g (Fin.natAdd p j) • u j = 0 := by
      simpa [hw0] using hg
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    · exact Fintype.linearIndependent_iff.mp hw _ hw0 i
    · exact Fintype.linearIndependent_iff.mp hu _ hu0 j

/-- **Decomposable Subspace Incidence**: a decomposable $p$-vector $z \in \bigwedge^p_K V$
wedge-annihilates $L \in \mathrm{Gr}_K(\ell, V)$ if and only if $L$ and $\mathrm{Ann}(z)$ are not
disjoint (i.e., $L \cap \mathrm{Ann}(z) \ne \{0\}$). -/
theorem wedgeAnnihilates_iff_not_disjoint {p ℓ : ℕ} {z : ⋀[K]^p V}
    (hz : exteriorPower.IsDecomposable z) (L : Grassmannian K ℓ V) :
    WedgeAnnihilates z L ↔ ¬ Disjoint L.submodule (exteriorPower.annihilatorSubspace z) := by
  obtain ⟨w, hw, rfl⟩ := hz.exists_linearIndependent
  let bL := Module.finBasisOfFinrankEq K L.submodule L.finrank_submodule
  have hu : LinearIndependent K (L.submodule.subtype ∘ bL) :=
    bL.linearIndependent.map' L.submodule.subtype L.submodule.ker_subtype
  have hspan_u : Submodule.span K (Set.range (L.submodule.subtype ∘ bL)) = L.submodule :=
    span_range_subtype_comp_basis bL
  rw [wedgeAnnihilates_iff_of_basis bL, exteriorPower.wedge_ιMulti, ← not_iff_not]
  change exteriorPower.ιMulti K (p + ℓ) (Fin.append w (L.submodule.subtype ∘ bL)) ≠ 0 ↔ _
  rw [exteriorPower.ιMulti_ne_zero_iff, linearIndependent_append_iff_disjoint hw hu,
    exteriorPower.annihilatorSubspace_ιMulti_eq_span hw, hspan_u, not_not, disjoint_comm]

/-- Complemented form of decomposable subspace incidence: $z$ does not wedge-annihilate $L$ if
and only if $L$ and $\mathrm{Ann}(z)$ are disjoint. -/
theorem not_wedgeAnnihilates_iff_disjoint {p ℓ : ℕ} {z : ⋀[K]^p V}
    (hz : exteriorPower.IsDecomposable z) (L : Grassmannian K ℓ V) :
    ¬ WedgeAnnihilates z L ↔ Disjoint L.submodule (exteriorPower.annihilatorSubspace z) := by
  rw [wedgeAnnihilates_iff_not_disjoint hz, not_not]

/-- Infimum form of decomposable subspace incidence: $z$ does not wedge-annihilate $L$ if and
only if $L \sqcap \mathrm{Ann}(z) = \bot$. -/
theorem not_wedgeAnnihilates_iff_inf_eq_bot {p ℓ : ℕ} {z : ⋀[K]^p V}
    (hz : exteriorPower.IsDecomposable z) (L : Grassmannian K ℓ V) :
    ¬ WedgeAnnihilates z L ↔ L.submodule ⊓ exteriorPower.annihilatorSubspace z = ⊥ := by
  rw [not_wedgeAnnihilates_iff_disjoint hz, disjoint_iff]

/-- In complementary degrees $p + \ell = \dim_K V$ with volume isomorphism
$\mathrm{vol} : \bigwedge^{\dim_K V}_K V \simeq_K K$, `Grassmannian.WedgeAnnihilates` holds if and
only if `exteriorPower.wedgePairing` vanishes on $z$ and the Plücker vector of a basis of $L$. -/
theorem wedgeAnnihilates_iff_wedgePairing_eq_zero_of_basis {p ℓ : ℕ}
    (vol : ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K) (hpℓ : p + ℓ = Module.finrank K V)
    {z : ⋀[K]^p V} {L : Grassmannian K ℓ V} (bL : Module.Basis (Fin ℓ) K L.submodule) :
    WedgeAnnihilates z L ↔
      exteriorPower.wedgePairing vol hpℓ z
        (exteriorPower.ιMulti K ℓ (L.submodule.subtype ∘ bL)) = 0 := by
  rw [wedgeAnnihilates_iff_of_basis bL, exteriorPower.wedgePairing_eq_zero_iff vol hpℓ]

/-- Under the perfect pairing isomorphism
$(\text{`exteriorPower.wedgePairing`}\,\mathrm{vol}\,hp\ell).\text{`toPerfPair`} :
\bigwedge^p_K V \simeq_K (\bigwedge^\ell_K V)^*$, a linear functional
$\varphi \in (\bigwedge^\ell_K V)^*$ corresponds to a $p$-vector wedge-annihilating $L$ if and
only if $\varphi$ vanishes on the Plücker vector of $L$. -/
theorem wedgeAnnihilates_toPerfPair_symm_iff_of_basis [FiniteDimensional K V] {p ℓ : ℕ}
    (vol : ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K) (hpℓ : p + ℓ = Module.finrank K V)
    (φ : Module.Dual K (⋀[K]^ℓ V)) {L : Grassmannian K ℓ V}
    (bL : Module.Basis (Fin ℓ) K L.submodule) :
    WedgeAnnihilates ((exteriorPower.wedgePairing vol hpℓ).toPerfPair.symm φ) L ↔
      φ (exteriorPower.ιMulti K ℓ (L.submodule.subtype ∘ bL)) = 0 := by
  rw [wedgeAnnihilates_iff_wedgePairing_eq_zero_of_basis vol hpℓ bL]
  have happ := LinearMap.apply_symm_toPerfPair_self (p := exteriorPower.wedgePairing vol hpℓ) φ
  rw [happ]

end Grassmannian

end GrassmannianWedgeIncidence

section NoginFiniteFieldBound

namespace Grassmannian

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Over a finite field $K$ of cardinality $q$, in complementary degrees $p + \ell = \dim_K V$,
every decomposable $p$-vector $z \in \bigwedge^p_K V$ fails to wedge-annihilate exactly
$q^{\ell p}$ subspaces in $\mathrm{Gr}_K(\ell, V)$. -/
theorem card_not_wedgeAnnihilates_of_isDecomposable [Fintype K] [FiniteDimensional K V]
    {p ℓ : ℕ} (hpℓ : p + ℓ = Module.finrank K V) {z : ⋀[K]^p V}
    (hz : exteriorPower.IsDecomposable z) :
    Nat.card {L : Grassmannian K ℓ V // ¬ WedgeAnnihilates z L} =
      Fintype.card K ^ (ℓ * p) := by
  let a := exteriorPower.annihilatorSubspace z
  have hequiv : {L : Grassmannian K ℓ V // ¬ WedgeAnnihilates z L} ≃
      {b : Submodule K V //
        Module.finrank K b = Module.finrank K (⊥ : Submodule K V) + ℓ ∧ b ⊓ a = ⊥} :=
    { toFun := fun L ↦
        ⟨L.val.submodule, by simp [L.val.finrank_submodule],
          (not_wedgeAnnihilates_iff_inf_eq_bot hz L.val).mp L.property⟩
      invFun := fun b ↦
        ⟨⟨b.val, inferInstance, by simpa using b.property.1⟩,
          (not_wedgeAnnihilates_iff_inf_eq_bot hz _).mpr b.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have ha : Module.finrank K a = p := exteriorPower.finrank_annihilatorSubspace_of_isDecomposable hz
  rw [Nat.card_congr hequiv, Submodule.natCard_finrank_eq_add_and_inf_eq a ⊥ bot_le ℓ,
    ha, finrank_bot, show Module.finrank K V - p = ℓ by omega, qBinom_self, one_mul,
    Nat.sub_zero, mul_comm, Nat.card_eq_fintype_card]

private noncomputable def projSubspaceEquiv {U : Submodule K V} :
    {P : Projectivization K V // P.submodule ≤ U} ≃ Projectivization K U :=
  let toF (P : {P : Projectivization K V // P.submodule ≤ U}) : Projectivization K U :=
    Projectivization.mk K ⟨P.val.rep, P.property (by
      rw [P.val.submodule_eq]
      exact Submodule.mem_span_singleton_self P.val.rep)⟩
      (fun h ↦ P.val.rep_ne_zero (congr_arg Subtype.val h))
  let invF (Q : Projectivization K U) : {P : Projectivization K V // P.submodule ≤ U} :=
    ⟨Projectivization.map U.subtype U.injective_subtype Q, by
      induction Q using Projectivization.ind with
      | h u hu =>
        rw [Projectivization.map_mk, Projectivization.submodule_mk,
          Submodule.span_singleton_le_iff_mem]
        exact u.property⟩
  have hleft : Function.LeftInverse invF toF := fun P ↦ by
    ext1
    change Projectivization.map U.subtype U.injective_subtype
      (Projectivization.mk K ⟨P.val.rep, _⟩ _) = P.val
    rw [Projectivization.map_mk]
    exact P.val.mk_rep
  { toFun := toF
    invFun := invF
    left_inv := hleft
    right_inv := fun Q ↦ Projectivization.map_injective U.subtype U.injective_subtype
      (congr_arg Subtype.val (hleft (invF Q))) }

private lemma wedgeAnnihilates_of_mem_annihilatorSubspace {p k : ℕ} {z : ⋀[K]^p V}
    {P : Projectivization K V} (hP : P.submodule ≤ exteriorPower.annihilatorSubspace z)
    {L : Grassmannian K (k + 1) V} (hPL : P.submodule ≤ L.submodule) :
    WedgeAnnihilates z L := by
  have hrep_ann : P.rep ∈ exteriorPower.annihilatorSubspace z := by
    apply hP
    rw [P.submodule_eq]
    exact Submodule.mem_span_singleton_self P.rep
  have hrep_L : P.rep ∈ L.submodule := by
    apply hPL
    rw [P.submodule_eq]
    exact Submodule.mem_span_singleton_self P.rep
  let pL : L.submodule := ⟨P.rep, hrep_L⟩
  have hpL_ne : pL ≠ 0 := fun h ↦ P.rep_ne_zero (congr_arg Subtype.val h)
  let P' : Submodule K L.submodule := K ∙ pL
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl P'
  have hfinP' : Module.finrank K P' = 1 := finrank_span_singleton hpL_ne
  have hfinC' : Module.finrank K C' = k := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hC'
    have hL := L.finrank_submodule
    omega
  let bC' : Module.Basis (Fin k) K C' := Module.finBasisOfFinrankEq K C' hfinC'
  let vL : Fin (k + 1) → L.submodule := Fin.cons pL (C'.subtype ∘ bC')
  have hvL_li : LinearIndependent K vL := by
    rw [linearIndependent_finCons]
    refine ⟨bC'.linearIndependent.map' C'.subtype C'.ker_subtype, fun hmem ↦ ?_⟩
    have hin_C' : pL ∈ C' := by
      rw [← span_range_subtype_comp_basis bC']
      exact hmem
    have hin_bot : pL ∈ P' ⊓ C' := ⟨Submodule.mem_span_singleton_self pL, hin_C'⟩
    rw [hC'.inf_eq_bot, Submodule.mem_bot] at hin_bot
    exact hpL_ne hin_bot
  have hvL_span : ⊤ ≤ Submodule.span K (Set.range vL) := by
    rw [Fin.range_cons, Submodule.span_insert, span_range_subtype_comp_basis bC',
      show (K ∙ pL) = P' from rfl, hC'.sup_eq_top]
  let bL : Module.Basis (Fin (k + 1)) K L.submodule := Module.Basis.mk hvL_li hvL_span
  have hbL : L.submodule.subtype ∘ bL = L.submodule.subtype ∘ vL := by
    ext i
    simp [bL]
  rw [wedgeAnnihilates_iff_of_basis bL, hbL, ← Subtype.coe_inj, ZeroMemClass.coe_zero,
    exteriorPower.coe_wedge, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]
  have hv0 : (L.submodule.subtype ∘ vL) 0 = P.rep := rfl
  rw [hv0, ← mul_assoc, exteriorPower.mem_annihilatorSubspace_iff_mul_ι_eq_zero.mp hrep_ann,
    zero_mul]

private lemma wedge_one_eq_map_proj_of_isCompl {p : ℕ} (z : ⋀[K]^p V)
    (P : Projectivization K V) {C : Submodule K V} (hPC : IsCompl P.submodule C) :
    exteriorPower.wedge K V p 1 z ((exteriorPower.oneEquiv K V).symm P.rep) =
      exteriorPower.wedge K V p 1
        (exteriorPower.map p (C.subtype.comp (C.projectionOnto P.submodule hPC.symm)) z)
        ((exteriorPower.oneEquiv K V).symm P.rep) := by
  let π : V →ₗ[K] V := C.subtype.comp (C.projectionOnto P.submodule hPC.symm)
  change ((exteriorPower.wedge K V p 1).flip ((exteriorPower.oneEquiv K V).symm P.rep)) z =
    (((exteriorPower.wedge K V p 1).flip ((exteriorPower.oneEquiv K V).symm P.rep)).comp
      (exteriorPower.map p π)) z
  refine LinearMap.congr_fun (exteriorPower.linearMap_ext ?_) z
  ext w
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.flip_apply,
    exteriorPower.map_apply_ιMulti, exteriorPower.oneEquiv_symm_apply, exteriorPower.wedge_ιMulti]
  refine congr_arg Subtype.val
    (Submodule.ιMulti_eq_of_sub_mem P.submodule {Fin.natAdd p (0 : Fin 1)} ?_ ?_ ?_ ?_)
  · simp [P.finrank_submodule]
  · intro i hi
    rw [Finset.mem_singleton.mp hi, Fin.append_right, P.submodule_eq]
    exact Submodule.mem_span_singleton_self P.rep
  · intro i hi
    rw [Finset.mem_singleton.mp hi, Fin.append_right, Fin.append_right]
  · intro i
    refine Fin.addCases (fun j _ ↦ ?_) (fun j hi ↦ ?_) i
    · simp only [Fin.append_left, Function.comp_apply]
      rw [← Submodule.ker_projectionOnto hPC.symm, LinearMap.mem_ker, map_sub]
      dsimp only [π, LinearMap.comp_apply]
      rw [Submodule.coe_subtype, Submodule.projectionOnto_apply_left, sub_self]
    · exfalso
      fin_cases j
      exact hi (Finset.mem_singleton_self _)

private noncomputable def grassmannianOverLineEquiv [FiniteDimensional K V] {k : ℕ}
    (P : Projectivization K V) {C : Submodule K V} (hPC : IsCompl P.submodule C) :
    {L : Grassmannian K (k + 1) V // P.submodule ≤ L.submodule} ≃ Grassmannian K k C where
  toFun L :=
    ⟨L.val.submodule.comap C.subtype, inferInstance, by
      have hmap : (L.val.submodule.comap C.subtype).map C.subtype = L.val.submodule ⊓ C := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_comm]
      have heq_fin : Module.finrank K ↥(L.val.submodule.comap C.subtype) =
          Module.finrank K ↥(L.val.submodule ⊓ C) := by
        calc Module.finrank K ↥(L.val.submodule.comap C.subtype)
            = Module.finrank K ↥((L.val.submodule.comap C.subtype).map C.subtype) :=
              LinearEquiv.finrank_eq
                ((L.val.submodule.comap C.subtype).equivMapOfInjective C.subtype
                    C.injective_subtype)
          _ = Module.finrank K ↥(L.val.submodule ⊓ C) := by rw [hmap]
      have hsup : P.submodule ⊔ (L.val.submodule ⊓ C) = L.val.submodule := by
        rw [inf_comm, ← sup_inf_assoc_of_le C L.property, hPC.sup_eq_top, top_inf_eq]
      have hinf : P.submodule ⊓ (L.val.submodule ⊓ C) = ⊥ :=
        eq_bot_iff.mpr (inf_le_inf_left P.submodule inf_le_right |>.trans hPC.inf_eq_bot.le)
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq P.submodule (L.val.submodule ⊓ C)
      rw [hsup, hinf, finrank_bot, add_zero, L.val.finrank_submodule, P.finrank_submodule,
        ← heq_fin] at hadd
      omega⟩
  invFun L' :=
    ⟨⟨P.submodule ⊔ L'.submodule.map C.subtype, inferInstance, by
        have hle_C : L'.submodule.map C.subtype ≤ C := by
          rintro _ ⟨x, _, rfl⟩
          exact x.property
        have hinf : P.submodule ⊓ L'.submodule.map C.subtype = ⊥ :=
          eq_bot_iff.mpr ((inf_le_inf_left _ hle_C).trans hPC.inf_eq_bot.le)
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq P.submodule
          (L'.submodule.map C.subtype)
        have hmap_fin : Module.finrank K ↥(L'.submodule.map C.subtype) = k := by
          rw [← LinearEquiv.finrank_eq
            (L'.submodule.equivMapOfInjective C.subtype C.injective_subtype), L'.finrank_submodule]
        rw [hinf, finrank_bot, add_zero, P.finrank_submodule, hmap_fin] at hadd
        omega⟩, le_sup_left⟩
  left_inv L := by
    ext1
    apply Grassmannian.ext
    change P.submodule ⊔ (L.val.submodule.comap C.subtype).map C.subtype = L.val.submodule
    rw [Submodule.map_comap_eq, Submodule.range_subtype,
      ← sup_inf_assoc_of_le C L.property, hPC.sup_eq_top, top_inf_eq]
  right_inv L' := by
    apply Grassmannian.ext
    change (P.submodule ⊔ L'.submodule.map C.subtype).comap C.subtype = L'.submodule
    have hle : L'.submodule.map C.subtype ≤ C := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    have hmod : C ⊓ (P.submodule ⊔ L'.submodule.map C.subtype) = L'.submodule.map C.subtype := by
      rw [inf_comm, sup_comm, sup_inf_assoc_of_le P.submodule hle, hPC.inf_eq_bot, sup_bot_eq]
    apply Submodule.map_injective_of_injective C.injective_subtype
    rw [Submodule.map_comap_eq, Submodule.range_subtype, hmod]

private lemma wedgeAnnihilates_grassmannianOverLineEquiv_iff [FiniteDimensional K V]
    {p k : ℕ} (hpC : p + k = Module.finrank K V - 1) {z : ⋀[K]^p V}
    (P : Projectivization K V) {C : Submodule K V} (hPC : IsCompl P.submodule C)
    (L : {L : Grassmannian K (k + 1) V // P.submodule ≤ L.submodule}) :
    WedgeAnnihilates z L.val ↔
      WedgeAnnihilates
        (exteriorPower.map p (C.projectionOnto P.submodule hPC.symm) z)
        (grassmannianOverLineEquiv P hPC L) := by
  set zC := exteriorPower.map p (C.projectionOnto P.submodule hPC.symm) z
  set L' := grassmannianOverLineEquiv P hPC L
  have hfinC : Module.finrank K C = p + k := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hPC
    rw [P.finrank_submodule] at hadd
    omega
  let bL' := Module.finBasisOfFinrankEq K L'.submodule L'.finrank_submodule
  let u : Fin k → C := L'.submodule.subtype ∘ bL'
  let v : Fin (k + 1) → V := Fin.cons P.rep (C.subtype ∘ u)
  have hL_eq : L.val.submodule = P.submodule ⊔ L'.submodule.map C.subtype := by
    have hleft := (grassmannianOverLineEquiv P hPC).left_inv L
    exact (congr_arg (fun X ↦ X.val.submodule) hleft).symm
  have hspan_v : Submodule.span K (Set.range v) = L.val.submodule := by
    rw [hL_eq, Fin.range_cons, Submodule.span_insert, ← P.submodule_eq]
    congr 1
    change Submodule.span K (Set.range (C.subtype ∘ L'.submodule.subtype ∘ bL')) = _
    rw [Set.range_comp, ← Submodule.map_span, span_range_subtype_comp_basis bL']
  have hv_mem : ∀ i, v i ∈ L.val.submodule := fun i ↦ by
    rw [← hspan_v]
    exact Submodule.subset_span (Set.mem_range_self i)
  have hv_li : LinearIndependent K v := by
    rw [linearIndependent_finCons]
    have hu_li : LinearIndependent K u :=
      bL'.linearIndependent.map' L'.submodule.subtype L'.submodule.ker_subtype
    refine ⟨hu_li.map' C.subtype C.ker_subtype, fun hmem ↦ ?_⟩
    have hsub_C : Submodule.span K (Set.range (C.subtype ∘ u)) ≤ C := by
      rw [Set.range_comp, ← Submodule.map_span]
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    have hin_P : P.rep ∈ P.submodule := by
      rw [P.submodule_eq]
      exact Submodule.mem_span_singleton_self P.rep
    have hin_bot : P.rep ∈ P.submodule ⊓ C := ⟨hin_P, hsub_C hmem⟩
    rw [hPC.inf_eq_bot, Submodule.mem_bot] at hin_bot
    exact P.rep_ne_zero hin_bot
  let bLv : Module.Basis (Fin (k + 1)) K L.val.submodule :=
    Module.Basis.mk (v := fun i ↦ ⟨v i, hv_mem i⟩)
      (LinearIndependent.of_comp L.val.submodule.subtype hv_li)
      (by
        have hmap_span :
            (Submodule.span K (Set.range fun i ↦ (⟨v i, hv_mem i⟩ : L.val.submodule))).map
                L.val.submodule.subtype =
              (⊤ : Submodule K L.val.submodule).map L.val.submodule.subtype := by
          rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
          exact hspan_v
        exact (Submodule.map_injective_of_injective L.val.submodule.injective_subtype hmap_span).ge)
  have hbLv : L.val.submodule.subtype ∘ bLv = v := by
    ext i
    simp [bLv]
  rw [wedgeAnnihilates_iff_of_basis bLv, hbLv, wedgeAnnihilates_iff_of_basis bL',
    ← Subtype.coe_inj, ZeroMemClass.coe_zero, exteriorPower.coe_wedge,
    exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]
  have hv_tail : Matrix.vecTail v = C.subtype ∘ u := by
    ext j
    simp [Matrix.vecTail, v]
  have hv0 : v 0 = P.rep := rfl
  rw [hv0, hv_tail, ← mul_assoc]
  have hw1 : (z : ExteriorAlgebra K V) * ExteriorAlgebra.ι K P.rep =
      (exteriorPower.map p C.subtype zC : ExteriorAlgebra K V) * ExteriorAlgebra.ι K P.rep := by
    have h := congr_arg (fun w : ⋀[K]^(p + 1) V ↦ (w : ExteriorAlgebra K V))
      (wedge_one_eq_map_proj_of_isCompl z P hPC)
    rw [exteriorPower.coe_wedge, exteriorPower.coe_wedge, exteriorPower.oneEquiv_symm_apply,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply] at h
    simpa [exteriorPower.map_comp, zC] using h
  have hcomm : ExteriorAlgebra.ι K P.rep * ExteriorAlgebra.ιMulti K k (C.subtype ∘ u) =
      (-1 : K) ^ k •
        (ExteriorAlgebra.ιMulti K k (C.subtype ∘ u) * ExteriorAlgebra.ι K P.rep) := by
    have h1 : ExteriorAlgebra.ι K P.rep = ExteriorAlgebra.ιMulti K 1 (fun _ ↦ P.rep) := by
      rw [ExteriorAlgebra.ιMulti_succ_apply]
      simp
    rw [h1, TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul, mul_one]
  have hpow : (-1 : K) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)
  rw [hw1, mul_assoc, hcomm, mul_smul_comm, ← mul_assoc,
    ← exteriorPower.ιMulti_apply_coe, ← exteriorPower.map_apply_ιMulti,
    ← exteriorPower.coe_wedge, exteriorPower.wedge_map_apply C.subtype,
    smul_eq_zero, or_iff_right hpow]
  let bC : Module.Basis (Fin (p + k)) K C := Module.finBasisOfFinrankEq K C hfinC
  set w_top := exteriorPower.wedge K C p k zC (exteriorPower.ιMulti K k u)
  obtain ⟨d, hw_top_eq⟩ := top_exteriorPower_eq_smul_ιMulti bC w_top
  have htop_li : LinearIndependent K
      (Fin.append (C.subtype ∘ bC) (fun _ : Fin 1 ↦ P.rep)) := by
    have hbC_li : LinearIndependent K (C.subtype ∘ bC) :=
      bC.linearIndependent.map' C.subtype C.ker_subtype
    have hP_li : LinearIndependent K (fun _ : Fin 1 ↦ P.rep) :=
      Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
        fin_cases i
        simpa [P.rep_ne_zero] using hg
    rw [linearIndependent_append_iff_disjoint hbC_li hP_li,
      span_range_subtype_comp_basis bC, Set.range_const, ← P.submodule_eq]
    exact hPC.symm.disjoint
  have htop_ne : (exteriorPower.map (p + k) C.subtype (exteriorPower.ιMulti K (p + k) bC) :
      ExteriorAlgebra K V) * ExteriorAlgebra.ι K P.rep ≠ 0 := by
    have h1 : ExteriorAlgebra.ι K P.rep =
        (exteriorPower.ιMulti K 1 (fun _ ↦ P.rep) : ExteriorAlgebra K V) := by
      rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply]
      simp
    rw [exteriorPower.map_apply_ιMulti, h1, ← exteriorPower.coe_wedge,
      exteriorPower.wedge_ιMulti, ne_eq, ZeroMemClass.coe_eq_zero, ← ne_eq,
      exteriorPower.ιMulti_ne_zero_iff]
    exact htop_li
  have hibC_ne : exteriorPower.ιMulti K (p + k) bC ≠ 0 :=
    (exteriorPower.ιMulti_ne_zero_iff bC).mpr bC.linearIndependent
  change (exteriorPower.map (p + k) C.subtype w_top : ExteriorAlgebra K V) *
    ExteriorAlgebra.ι K P.rep = 0 ↔ w_top = 0
  rw [hw_top_eq, map_smul, SetLike.val_smul, smul_mul_assoc,
    smul_eq_zero, or_iff_left htop_ne, smul_eq_zero, or_iff_left hibC_ne]

private lemma nogin_induction [Fintype K] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∀ {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      {p : ℕ}, ℓ < Module.finrank K W → p + ℓ = Module.finrank K W →
      ∀ {z : ⋀[K]^p W}, z ≠ 0 →
      Fintype.card K ^ (ℓ * p) ≤ Nat.card {L : Grassmannian K ℓ W // ¬ WedgeAnnihilates z L} ∧
        (Nat.card {L : Grassmannian K ℓ W // ¬ WedgeAnnihilates z L} =
          Fintype.card K ^ (ℓ * p) → exteriorPower.IsDecomposable z) := by
  induction ℓ with
  | zero => omega
  | succ m ihm =>
    intro W _ _ _ p hmW hpm z hz
    rcases m with _ | k
    · have hp : 1 ≤ p := by omega
      have hdec : exteriorPower.IsDecomposable z :=
        exteriorPower.isDecomposable_of_finrank_eq_succ hp hpm.symm hz
      have hcard := card_not_wedgeAnnihilates_of_isDecomposable hpm hdec
      exact ⟨hcard.ge, fun _ ↦ hdec⟩
    · classical
      set ℓ' := k + 1
      have hℓ' : 1 ≤ ℓ' := Nat.succ_le_succ (Nat.zero_le k)
      have hp : 1 ≤ p := by omega
      set q := Fintype.card K
      have hq_pos : 0 < q := Fintype.card_pos
      set Nk := ∑ i ∈ Finset.range (ℓ' + 1), q ^ i
      have hNk_pos : 0 < Nk := by
        dsimp only [Nk]
        rw [Finset.sum_range_succ', pow_zero]
        omega
      have : Finite W := Module.finite_of_finite K
      cases nonempty_fintype W
      cases nonempty_fintype (Projectivization K W)
      cases nonempty_fintype (Grassmannian K (ℓ' + 1) W)
      let Inc := {PL : Projectivization K W × Grassmannian K (ℓ' + 1) W //
        PL.1.submodule ≤ PL.2.submodule ∧ ¬ WedgeAnnihilates z PL.2}
      let SL := {L : Grassmannian K (ℓ' + 1) W // ¬ WedgeAnnihilates z L}
      let eRight : Inc ≃ Σ L : SL, {P : Projectivization K W // P.submodule ≤ L.val.submodule} :=
        { toFun := fun x ↦ ⟨⟨x.val.2, x.property.2⟩, ⟨x.val.1, x.property.1⟩⟩
          invFun := fun y ↦ ⟨(y.2.val, y.1.val), ⟨y.2.property, y.1.property⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hcard_right : Nat.card Inc = Nat.card SL * Nk := by
        rw [Nat.card_congr eRight, Nat.card_sigma]
        have hfib : ∀ L : SL,
            Nat.card {P : Projectivization K W // P.submodule ≤ L.val.submodule} = Nk := by
          intro L
          rw [Nat.card_congr projSubspaceEquiv,
            Projectivization.card_of_finrank K L.val.submodule L.val.finrank_submodule,
            Nat.card_eq_fintype_card]
        simp_rw [hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
      let GoodP := {P : Projectivization K W //
        ¬ P.submodule ≤ exteriorPower.annihilatorSubspace z}
      let BadP := {P : Projectivization K W //
        P.submodule ≤ exteriorPower.annihilatorSubspace z}
      let Fib (P : Projectivization K W) :=
        {L : Grassmannian K (ℓ' + 1) W // P.submodule ≤ L.submodule ∧ ¬ WedgeAnnihilates z L}
      let eLeft : Inc ≃ Σ P : GoodP, Fib P.val :=
        { toFun := fun x ↦
            ⟨⟨x.val.1, fun hP ↦ x.property.2
                (wedgeAnnihilates_of_mem_annihilatorSubspace hP x.property.1)⟩,
              ⟨x.val.2, x.property.1, x.property.2⟩⟩
          invFun := fun y ↦ ⟨(y.1.val, y.2.val), y.2.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hfib_ge : ∀ P : GoodP, q ^ (ℓ' * p) ≤ Nat.card (Fib P.val) := by
        intro P
        obtain ⟨C, hPC⟩ := Submodule.exists_isCompl P.val.submodule
        have hfinC : Module.finrank K C = p + ℓ' := by
          have hadd := Submodule.finrank_add_eq_of_isCompl hPC
          rw [P.val.finrank_submodule] at hadd
          omega
        set zC := exteriorPower.map p (C.projectionOnto P.val.submodule hPC.symm) z
        have hzC : zC ≠ 0 := by
          intro hz0
          apply P.property
          rw [P.val.submodule_eq, Submodule.span_singleton_le_iff_mem,
            exteriorPower.mem_annihilatorSubspace_iff,
            wedge_one_eq_map_proj_of_isCompl z P.val hPC,
            LinearMap.congr_fun (exteriorPower.map_comp _ _) z]
          change exteriorPower.wedge K W p 1 (exteriorPower.map p C.subtype zC) _ = 0
          rw [hz0, map_zero, map_zero, LinearMap.zero_apply]
        have hpC : p + ℓ' = Module.finrank K W - 1 := by omega
        have hinv_not : ∀ L' : {L' : Grassmannian K ℓ' C // ¬ WedgeAnnihilates zC L'},
            ¬ WedgeAnnihilates z ((grassmannianOverLineEquiv P.val hPC).symm L'.val).val := by
          intro L' h
          have hiff := wedgeAnnihilates_grassmannianOverLineEquiv_iff (z := z) hpC P.val hPC
            ((grassmannianOverLineEquiv P.val hPC).symm L'.val)
          rw [(grassmannianOverLineEquiv P.val hPC).apply_symm_apply L'.val] at hiff
          exact L'.property (hiff.mp h)
        let eFib : Fib P.val ≃ {L' : Grassmannian K ℓ' C // ¬ WedgeAnnihilates zC L'} :=
          { toFun := fun L ↦
              ⟨grassmannianOverLineEquiv P.val hPC ⟨L.val, L.property.1⟩,
                fun h ↦ L.property.2 ((wedgeAnnihilates_grassmannianOverLineEquiv_iff hpC P.val hPC
                  ⟨L.val, L.property.1⟩).mpr h)⟩
            invFun := fun L' ↦
              let L0 := (grassmannianOverLineEquiv P.val hPC).symm L'.val
              ⟨L0.val, L0.property, hinv_not L'⟩
            left_inv := fun L ↦ by
              apply Subtype.ext
              dsimp only
              exact congr_arg Subtype.val
                ((grassmannianOverLineEquiv P.val hPC).symm_apply_apply ⟨L.val, L.property.1⟩)
            right_inv := fun L' ↦
              Subtype.ext ((grassmannianOverLineEquiv P.val hPC).apply_symm_apply L'.val) }
        rw [Nat.card_congr eFib]
        exact (ihm hℓ' (by omega) hfinC.symm hzC).1
      have hcard_left_ge : Nat.card GoodP * q ^ (ℓ' * p) ≤ Nat.card Inc := by
        rw [Nat.card_congr eLeft, Nat.card_sigma]
        have hle := Finset.sum_le_sum (s := Finset.univ) fun P : GoodP ↦ fun _ ↦ hfib_ge P
        simpa [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
          using hle
      set r := Module.finrank K (exteriorPower.annihilatorSubspace z)
      have hr_le : r ≤ p := exteriorPower.finrank_annihilatorSubspace_le hz
      have hGoodBad : Nat.card BadP + Nat.card GoodP = Nat.card (Projectivization K W) := by
        rw [← Nat.card_sum]
        exact Nat.card_congr (Equiv.sumCompl _)
      have hBad : Nat.card BadP = ∑ i ∈ Finset.range r, q ^ i := by
        rw [Nat.card_congr projSubspaceEquiv,
          Projectivization.card_of_finrank K (exteriorPower.annihilatorSubspace z) rfl,
          Nat.card_eq_fintype_card]
      have hTot : Nat.card (Projectivization K W) =
          ∑ i ∈ Finset.range (p + (ℓ' + 1)), q ^ i := by
        rw [Projectivization.card_of_finrank K W hpm.symm, Nat.card_eq_fintype_card]
      have hsplit : ∑ i ∈ Finset.range (p + (ℓ' + 1)), q ^ i =
          (∑ i ∈ Finset.range p, q ^ i) + q ^ p * Nk := by
        rw [Finset.sum_range_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_add]
      have hsum_r_le_p : ∑ i ∈ Finset.range r, q ^ i ≤ ∑ i ∈ Finset.range p, q ^ i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hr_le)
      have hGood_ge : q ^ p * Nk ≤ Nat.card GoodP := by
        omega
      have hmul_bound : q ^ ((ℓ' + 1) * p) * Nk ≤ Nat.card SL * Nk := by
        calc q ^ ((ℓ' + 1) * p) * Nk
            = (q ^ p * Nk) * q ^ (ℓ' * p) := by
              rw [Nat.succ_mul, add_comm (ℓ' * p) p, pow_add]
              ring
          _ ≤ Nat.card GoodP * q ^ (ℓ' * p) := Nat.mul_le_mul_right _ hGood_ge
          _ ≤ Nat.card Inc := hcard_left_ge
          _ = Nat.card SL * Nk := hcard_right
      have hge : q ^ ((ℓ' + 1) * p) ≤ Nat.card SL :=
        Nat.le_of_mul_le_mul_right hmul_bound hNk_pos
      refine ⟨hge, fun heq ↦ ?_⟩
      have hr_eq_p : r = p := by
        by_contra hne
        have hr_lt : r < p := lt_of_le_of_ne hr_le hne
        have hqr_pos : 0 < q ^ r := Nat.pow_pos hq_pos
        have hsum_strict : ∑ i ∈ Finset.range r, q ^ i < ∑ i ∈ Finset.range p, q ^ i := by
          calc ∑ i ∈ Finset.range r, q ^ i
              < ∑ i ∈ Finset.range r, q ^ i + q ^ r := by omega
            _ = ∑ i ∈ Finset.range (r + 1), q ^ i := (Finset.sum_range_succ _ r).symm
            _ ≤ ∑ i ∈ Finset.range p, q ^ i :=
              Finset.sum_le_sum_of_subset (Finset.range_mono hr_lt)
        have hGood_gt : q ^ p * Nk < Nat.card GoodP := by omega
        have hqlp_pos : 0 < q ^ (ℓ' * p) := Nat.pow_pos hq_pos
        have hstrict_mul : q ^ ((ℓ' + 1) * p) * Nk < Nat.card SL * Nk := by
          calc q ^ ((ℓ' + 1) * p) * Nk
              = (q ^ p * Nk) * q ^ (ℓ' * p) := by
                rw [Nat.succ_mul, add_comm (ℓ' * p) p, pow_add]
                ring
            _ < Nat.card GoodP * q ^ (ℓ' * p) := Nat.mul_lt_mul_of_pos_right hGood_gt hqlp_pos
            _ ≤ Nat.card Inc := hcard_left_ge
            _ = Nat.card SL * Nk := hcard_right
        rw [heq] at hstrict_mul
        exact lt_irrefl _ hstrict_mul
      exact (exteriorPower.isDecomposable_iff_finrank_annihilatorSubspace_eq hp hz).mpr hr_eq_p

/-- **Nogin's Lower Bound**: over a finite field $K$ of cardinality $q$ with
$1 \le \ell < \dim_K V$ and $p + \ell = \dim_K V$, every nonzero exterior vector
$z \in \bigwedge^p_K V$ fails to wedge-annihilate at least $q^{\ell p}$ points of
$\mathrm{Gr}_K(\ell, V)$. -/
theorem card_not_wedgeAnnihilates_ge [Fintype K] [FiniteDimensional K V] {p ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓV : ℓ < Module.finrank K V) (hpℓ : p + ℓ = Module.finrank K V)
    {z : ⋀[K]^p V} (hz : z ≠ 0) :
    Fintype.card K ^ (ℓ * p) ≤ Nat.card {L : Grassmannian K ℓ V // ¬ WedgeAnnihilates z L} :=
  (nogin_induction hℓ hℓV hpℓ hz).1

/-- **Nogin's Upper Bound**: over a finite field $K$ of cardinality $q$ with
$1 \le \ell < \dim_K V$ and $p + \ell = \dim_K V$, every nonzero exterior vector
$z \in \bigwedge^p_K V$ wedge-annihilates at most $|\mathrm{Gr}_K(\ell, V)| - q^{\ell p}$ points
of $\mathrm{Gr}_K(\ell, V)$. -/
theorem card_wedgeAnnihilates_le [Fintype K] [FiniteDimensional K V] {p ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓV : ℓ < Module.finrank K V) (hpℓ : p + ℓ = Module.finrank K V)
    {z : ⋀[K]^p V} (hz : z ≠ 0) :
    Nat.card {L : Grassmannian K ℓ V // WedgeAnnihilates z L} ≤
      Nat.card (Grassmannian K ℓ V) - Fintype.card K ^ (ℓ * p) := by
  classical
  have hsum : Nat.card {L : Grassmannian K ℓ V // WedgeAnnihilates z L} +
      Nat.card {L : Grassmannian K ℓ V // ¬ WedgeAnnihilates z L} =
      Nat.card (Grassmannian K ℓ V) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl _)
  have hge := card_not_wedgeAnnihilates_ge hℓ hℓV hpℓ hz
  omega

/-- **Nogin's Equality Characterization (Non-Annihilated Locus)**: over a finite field $K$ of
cardinality $q$ with $1 \le \ell < \dim_K V$ and $p + \ell = \dim_K V$, a nonzero exterior vector
$z \in \bigwedge^p_K V$ fails to wedge-annihilate exactly $q^{\ell p}$ points of
$\mathrm{Gr}_K(\ell, V)$ if and only if $z$ is decomposable. -/
theorem card_not_wedgeAnnihilates_eq_iff_isDecomposable [Fintype K] [FiniteDimensional K V]
    {p ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓV : ℓ < Module.finrank K V) (hpℓ : p + ℓ = Module.finrank K V)
    {z : ⋀[K]^p V} (hz : z ≠ 0) :
    Nat.card {L : Grassmannian K ℓ V // ¬ WedgeAnnihilates z L} =
      Fintype.card K ^ (ℓ * p) ↔ exteriorPower.IsDecomposable z :=
  ⟨(nogin_induction hℓ hℓV hpℓ hz).2, card_not_wedgeAnnihilates_of_isDecomposable hpℓ⟩

/-- **Nogin's Equality Characterization (Annihilated Hyperplane Section)**: over a finite field
$K$ of cardinality $q$ with $1 \le \ell < \dim_K V$ and $p + \ell = \dim_K V$, a nonzero exterior
vector $z \in \bigwedge^p_K V$ wedge-annihilates $|\mathrm{Gr}_K(\ell, V)| - q^{\ell p}$ points
of $\mathrm{Gr}_K(\ell, V)$ if and only if $z$ is decomposable. -/
theorem card_wedgeAnnihilates_eq_iff_isDecomposable [Fintype K] [FiniteDimensional K V]
    {p ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓV : ℓ < Module.finrank K V) (hpℓ : p + ℓ = Module.finrank K V)
    {z : ⋀[K]^p V} (hz : z ≠ 0) :
    Nat.card {L : Grassmannian K ℓ V // WedgeAnnihilates z L} =
      Nat.card (Grassmannian K ℓ V) - Fintype.card K ^ (ℓ * p) ↔
        exteriorPower.IsDecomposable z := by
  classical
  have hsum : Nat.card {L : Grassmannian K ℓ V // WedgeAnnihilates z L} +
      Nat.card {L : Grassmannian K ℓ V // ¬ WedgeAnnihilates z L} =
      Nat.card (Grassmannian K ℓ V) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl _)
  have hge := card_not_wedgeAnnihilates_ge hℓ hℓV hpℓ hz
  have hiff : (Nat.card {L : Grassmannian K ℓ V // WedgeAnnihilates z L} =
      Nat.card (Grassmannian K ℓ V) - Fintype.card K ^ (ℓ * p)) ↔
      Nat.card {L : Grassmannian K ℓ V // ¬ WedgeAnnihilates z L} =
        Fintype.card K ^ (ℓ * p) := by
    omega
  exact hiff.trans (card_not_wedgeAnnihilates_eq_iff_isDecomposable hℓ hℓV hpℓ hz)

end Grassmannian

end NoginFiniteFieldBound

section ConcreteWitnesses

namespace exteriorPower

/-- The canonical decomposable $2$-vector $e_0 \wedge e_1 \in \bigwedge^2_K K^4$ over a field
$K$. -/
noncomputable def stdDecomposable24 (K : Type*) [Field K] : ⋀[K]^2 (Fin 4 → K) :=
  ιMulti K 2 ![Pi.single 0 1, Pi.single 1 1]

/-- Definitional unfolding of `exteriorPower.stdDecomposable24`. -/
theorem stdDecomposable24_def (K : Type*) [Field K] :
    stdDecomposable24 K = ιMulti K 2 ![Pi.single 0 1, Pi.single 1 1] := by
  rfl

/-- Over any field $K$, $e_0 \wedge e_1 \in \bigwedge^2_K K^4$ is decomposable. -/
theorem isDecomposable_stdDecomposable24 (K : Type*) [Field K] :
    IsDecomposable (stdDecomposable24 K) := by
  rw [stdDecomposable24_def]
  refine isDecomposable_ιMulti_of_linearIndependent ?_
  have hcomp : (![Pi.single 0 (1 : K), Pi.single 1 (1 : K)] : Fin 2 → Fin 4 → K) =
      Pi.basisFun K (Fin 4) ∘ ![0, 1] := by
    ext i j
    fin_cases i <;> simp [Pi.basisFun_apply]
  rw [hcomp]
  exact (Pi.basisFun K (Fin 4)).linearIndependent.comp ![0, 1] (by decide)

/-- The canonical indecomposable $2$-vector $e_0 \wedge e_1 + e_2 \wedge e_3 \in \bigwedge^2_K K^4$
over a field $K$. -/
noncomputable def stdIndecomposable24 (K : Type*) [Field K] : ⋀[K]^2 (Fin 4 → K) :=
  ιMulti K 2 ![Pi.single 0 1, Pi.single 1 1] + ιMulti K 2 ![Pi.single 2 1, Pi.single 3 1]

/-- Definitional unfolding of `exteriorPower.stdIndecomposable24`. -/
theorem stdIndecomposable24_def (K : Type*) [Field K] :
    stdIndecomposable24 K =
      ιMulti K 2 ![Pi.single 0 1, Pi.single 1 1] +
        ιMulti K 2 ![Pi.single 2 1, Pi.single 3 1] := by
  rfl

private lemma pairingDual_proj_stdIndecomposable24_01 (K : Type*) [Field K] :
    pairingDual K (Fin 4 → K) 2
      (ιMulti K 2 ![LinearMap.proj (R := K) (0 : Fin 4), LinearMap.proj (1 : Fin 4)])
      (stdIndecomposable24 K) = 1 := by
  rw [stdIndecomposable24_def, map_add, pairingDual_ιMulti_ιMulti, pairingDual_ιMulti_ιMulti]
  have h1 : (Matrix.of fun i j : Fin 2 ↦
      (![LinearMap.proj (R := K) (0 : Fin 4), LinearMap.proj (1 : Fin 4)] j)
        ((![Pi.single 0 (1 : K), Pi.single 1 (1 : K)] : Fin 2 → Fin 4 → K) i)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h2 : (Matrix.of fun i j : Fin 2 ↦
      (![LinearMap.proj (R := K) (0 : Fin 4), LinearMap.proj (1 : Fin 4)] j)
        ((![Pi.single 2 (1 : K), Pi.single 3 (1 : K)] : Fin 2 → Fin 4 → K) i)) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h1, h2, Matrix.det_one, Matrix.det_zero, add_zero]

/-- Over any field $K$, $e_0 \wedge e_1 + e_2 \wedge e_3 \in \bigwedge^2_K K^4$ is nonzero. -/
theorem stdIndecomposable24_ne_zero (K : Type*) [Field K] :
    stdIndecomposable24 K ≠ 0 := by
  intro h
  have hp := pairingDual_proj_stdIndecomposable24_01 K
  rw [h, map_zero] at hp
  exact one_ne_zero hp.symm

/-- Over any field $K$, the wedge annihilator subspace of
$e_0 \wedge e_1 + e_2 \wedge e_3 \in \bigwedge^2_K K^4$ is $\bot$. -/
theorem annihilatorSubspace_stdIndecomposable24 (K : Type*) [Field K] :
    annihilatorSubspace (stdIndecomposable24 K) = ⊥ := by
  ext x
  rw [mem_annihilatorSubspace_iff, Submodule.mem_bot]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_zero, map_zero]⟩
  have eval_coord : ∀ a b c : Fin 4,
      (a = 0 ∧ b = 1 ∧ (c = 2 ∨ c = 3)) ∨ (a = 2 ∧ b = 3 ∧ (c = 0 ∨ c = 1)) → x c = 0 := by
    intro a b c habc
    let g : Fin 3 → Module.Dual K (Fin 4 → K) :=
      ![LinearMap.proj a, LinearMap.proj b, LinearMap.proj c]
    have h0 := pairingDual_ιMulti_wedge g (stdIndecomposable24 K) x
    rw [hx, map_zero, Fin.sum_univ_three] at h0
    have hdet : ∀ p q : Fin 4,
        pairingDual K (Fin 4 → K) 2
          (ιMulti K 2 ![LinearMap.proj (R := K) p, LinearMap.proj q])
          (stdIndecomposable24 K) =
          (if p = 0 ∧ q = 1 then 1 else if p = 1 ∧ q = 0 then -1 else 0) +
          (if p = 2 ∧ q = 3 then 1 else if p = 3 ∧ q = 2 then -1 else 0) := by
      intro p q
      rw [stdIndecomposable24_def, map_add, pairingDual_ιMulti_ιMulti, pairingDual_ιMulti_ιMulti]
      congr 1 <;>
        (rw [Matrix.det_fin_two]; fin_cases p <;> fin_cases q <;> simp)
    have hg0 : g ∘ (0 : Fin 3).succAbove = ![LinearMap.proj b, LinearMap.proj c] := by
      ext i v; fin_cases i <;> rfl
    have hg1 : g ∘ (1 : Fin 3).succAbove = ![LinearMap.proj a, LinearMap.proj c] := by
      ext i v; fin_cases i <;> rfl
    have hg2 : g ∘ (2 : Fin 3).succAbove = ![LinearMap.proj a, LinearMap.proj b] := by
      ext i v; fin_cases i <;> rfl
    rw [hg0, hg1, hg2, hdet b c, hdet a c, hdet a b] at h0
    rcases habc with ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ <;>
      simpa [g] using h0.symm
  ext c
  fin_cases c
  · exact eval_coord 2 3 0 (Or.inr ⟨rfl, rfl, Or.inl rfl⟩)
  · exact eval_coord 2 3 1 (Or.inr ⟨rfl, rfl, Or.inr rfl⟩)
  · exact eval_coord 0 1 2 (Or.inl ⟨rfl, rfl, Or.inl rfl⟩)
  · exact eval_coord 0 1 3 (Or.inl ⟨rfl, rfl, Or.inr rfl⟩)

/-- Over any field $K$, $e_0 \wedge e_1 + e_2 \wedge e_3 \in \bigwedge^2_K K^4$ is not
decomposable. -/
theorem not_isDecomposable_stdIndecomposable24 (K : Type*) [Field K] :
    ¬ IsDecomposable (stdIndecomposable24 K) := by
  intro h
  have hfin := finrank_annihilatorSubspace_of_isDecomposable h
  rw [annihilatorSubspace_stdIndecomposable24, finrank_bot] at hfin
  omega

end exteriorPower

namespace Grassmannian

/-- Over $\mathbb{F}_2^4$, the decomposable $2$-vector $e_0 \wedge e_1$ fails to wedge-annihilate
exactly $2^4 = 16$ planes in $\mathrm{Gr}_{\mathbb{F}_2}(2, \mathbb{F}_2^4)$. -/
theorem card_not_wedgeAnnihilates_stdDecomposable24_zmod_two :
    Nat.card {L : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2) //
      ¬ WedgeAnnihilates (exteriorPower.stdDecomposable24 (ZMod 2)) L} = 16 := by
  have hpℓ : 2 + 2 = Module.finrank (ZMod 2) (Fin 4 → ZMod 2) := by
    rw [Module.finrank_fin_fun]
  rw [card_not_wedgeAnnihilates_of_isDecomposable hpℓ
    (exteriorPower.isDecomposable_stdDecomposable24 (ZMod 2)), ZMod.card]
  norm_num

/-- Over $\mathbb{F}_2^4$, the indecomposable $2$-vector $e_0 \wedge e_1 + e_2 \wedge e_3$ fails
to wedge-annihilate strictly more than $16$ planes in
$\mathrm{Gr}_{\mathbb{F}_2}(2, \mathbb{F}_2^4)$. -/
theorem card_not_wedgeAnnihilates_stdIndecomposable24_zmod_two_gt :
    16 < Nat.card {L : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2) //
      ¬ WedgeAnnihilates (exteriorPower.stdIndecomposable24 (ZMod 2)) L} := by
  have hℓV : 2 < Module.finrank (ZMod 2) (Fin 4 → ZMod 2) := by
    rw [Module.finrank_fin_fun]
    decide
  have hpℓ : 2 + 2 = Module.finrank (ZMod 2) (Fin 4 → ZMod 2) := by
    rw [Module.finrank_fin_fun]
  have hz := exteriorPower.stdIndecomposable24_ne_zero (ZMod 2)
  have hge := card_not_wedgeAnnihilates_ge (by decide : 1 ≤ 2) hℓV hpℓ hz
  rw [ZMod.card] at hge
  change 16 ≤ _ at hge
  refine lt_of_le_of_ne hge fun heq ↦ ?_
  have heq' : Nat.card {L : Grassmannian (ZMod 2) 2 (Fin 4 → ZMod 2) //
      ¬ WedgeAnnihilates (exteriorPower.stdIndecomposable24 (ZMod 2)) L} =
      Fintype.card (ZMod 2) ^ (2 * 2) := by
    rw [ZMod.card]
    exact heq.symm
  exact exteriorPower.not_isDecomposable_stdIndecomposable24 (ZMod 2)
    ((card_not_wedgeAnnihilates_eq_iff_isDecomposable (by decide : 1 ≤ 2) hℓV hpℓ hz).mp heq')

end Grassmannian

end ConcreteWitnesses
