/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.KrullDimension
public import PaperLib.RingTheory.GradedAlgebra.HilbertReduction
public import PaperLib.RingTheory.StanleyReisner.FVector

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Hilbert Series and Combinatorial Krull Dimension of Stanley–Reisner Rings

Hilbert-series recurrences for graded quotients, polynomial-ring Hilbert series via multichoose
coefficients, explicit rational and fraction-free Hilbert series formulas for Stanley–Reisner face
rings in terms of face numbers and `h`-vectors, and combinatorial Krull dimension of
Stanley–Reisner rings over fields.

## Main results

- `GradedAlgebra.finrank_quotientPiece_add_eq_colon_add_sup`,
  `GradedAlgebra.finrank_quotientPiece_sup_singleton_of_lt`: degreewise dimension identities for
  the colon-ideal recurrence.
- `GradedAlgebra.hilbertSeries_quotientPiece_eq_X_pow_mul_colon_add_sup`,
  `MvPolynomial.hilbertSeries_quotient_eq_X_pow_mul_colon_add_sup`: exact colon-ideal Hilbert
  series recurrence `Hilb(A/I, t) = t^d * Hilb(A/(I : u), t) + Hilb(A/(I + (u)), t)`.
- `GradedAlgebra.hilbertSeries_quotientPiece_sup_ofList_of_isWeaklyRegular`,
  `MvPolynomial.hilbertSeries_quotient_idealOfList_of_isWeaklyRegular`,
  `MvPolynomial.hilbertSeries_quotient_sup_idealOfList_of_isWeaklyRegular`: Hilbert series of
  quotients by homogeneous weakly regular sequences.
- `MvPolynomial.hilbertSeries_mvPolynomial_mul_one_sub_X_pow`,
  `MvPolynomial.hilbertSeries_mvPolynomial_eq_invOfUnit_pow`,
  `MvPolynomial.hilbertSeries_quotient_idealOfList_mul_one_sub_X_pow`: Hilbert series of `k[σ]`
  and complete intersections.
- `MvPolynomial.hilbertSeries_stanleyReisnerRing_of_card_le`,
  `MvPolynomial.hilbertSeries_stanleyReisnerRing`,
  `MvPolynomial.hilbertSeries_stanleyReisnerRing_mul_one_sub_X_pow`,
  `MvPolynomial.hilbertSeries_stanleyReisnerRing_mul_one_sub_X_pow_eq_sum_hVector`,
  `MvPolynomial.coeff_hilbertSeries_stanleyReisnerRing_mul_one_sub_X_pow`:
  Stanley–Reisner Hilbert series in rational, fraction-free, and `h`-vector forms.
- `MvPolynomial.ringKrullDim_stanleyReisnerRing_eq_iSup_card`,
  `MvPolynomial.ringKrullDim_stanleyReisnerRing_eq_sup_card`,
  `MvPolynomial.sum_hVector_dim_pos_of_ne_bot`: combinatorial Krull dimension of
  `StanleyReisnerRing k Δ.toSetLowerSet` and pole-order nonvanishing.
- `MvPolynomial.hilbertSeries_edgePlusVertexFinThree_mul_sq`,
  `MvPolynomial.ringKrullDim_edgePlusVertexFinThree`,
  `MvPolynomial.hilbertSeries_simplexBoundary_fin_three_mul_sq`,
  `MvPolynomial.ringKrullDim_simplexBoundary_fin_three`,
  `MvPolynomial.colon_recurrence_edgePlusVertex_fin_three`: concrete `Fin 3` examples over `ℚ`.

## References

- R. P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Progress in Mathematics,
  Vol. 41, Birkhäuser, Boston, 1996, `doi:10.1007/b139094`.
- W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, rev. ed., Cambridge Studies in Advanced
  Mathematics, Vol. 39, Cambridge University Press, 1998, `doi:10.1017/cbo9780511608681`,
  `ISBN 0-521-56674-6`.
- E. Miller and B. Sturmfels, *Combinatorial Commutative Algebra*, Graduate Texts in Mathematics,
  Vol. 227, Springer, New York, 2005, `doi:10.1007/b138602`.
- J. Herzog and T. Hibi, *Monomial Ideals*, Graduate Texts in Mathematics, Vol. 260, Springer,
  London, 2011, `doi:10.1007/978-0-85729-106-6`.
- G. A. Reisner, *Cohen–Macaulay quotients of polynomial rings*, Adv. in Math. 21 (1976),
  30–49, `doi:10.1016/0001-8708(76)90114-6`.
* Mohammad Farrokhi Derakhshandeh Ghouchan, Ali Akbar Yazdan Pour, *Gröbner basis and Krull
  dimension of Lovász-Saks-Sherijver ideal associated to a tree*, arXiv:2305.18587 (2023)
  (source licensed under CC BY 4.0).

## Tags

Stanley-Reisner ring, Hilbert series, h-vector, f-vector, Krull dimension, regular sequence
-/

public section

namespace GradedAlgebra

/-! ### Exact Colon-Ideal Hilbert-Series Recurrence -/

section ColonRecurrence

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
  (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

private lemma proj_mul_of_right_mem {d : ℕ} {u : A} (hu : u ∈ 𝒜 d) (q : A) (i : ℕ) :
    GradedRing.proj 𝒜 (i + d) (q * u) = GradedRing.proj 𝒜 i q * u := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 q, Finset.sum_mul, map_sum]
  by_cases hi : i ∈ (DirectSum.decompose 𝒜 q).support
  · refine (Finset.sum_eq_single i (fun m _ hmi ↦ ?_) fun hni ↦ absurd hi hni).trans ?_
    · exact DirectSum.decompose_of_mem_ne 𝒜 (SetLike.GradedMul.mul_mem (SetLike.coe_mem _) hu)
        (fun heq ↦ hmi (add_right_cancel heq))
    · exact DirectSum.decompose_of_mem_same 𝒜 (SetLike.GradedMul.mul_mem (SetLike.coe_mem _) hu)
  · rw [GradedRing.proj_apply, DFinsupp.notMem_support_iff.mp hi, ZeroMemClass.coe_zero, zero_mul]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [GradedRing.proj_apply]
    exact DirectSum.decompose_of_mem_ne 𝒜 (SetLike.GradedMul.mul_mem (SetLike.coe_mem _) hu)
      (fun heq ↦ hi (add_right_cancel heq ▸ hm))

private lemma proj_mul_of_right_mem_of_lt {d : ℕ} {u : A} (hu : u ∈ 𝒜 d) (q : A)
    {n : ℕ} (hn : n < d) : GradedRing.proj 𝒜 n (q * u) = 0 := by
  classical
  conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 q, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [GradedRing.proj_apply]
  exact DirectSum.decompose_of_mem_ne 𝒜 (SetLike.GradedMul.mul_mem (SetLike.coe_mem _) hu)
    (by omega)

private noncomputable def quotientPieceFactorMap (I J : Ideal A) (hIJ : I ≤ J) (n : ℕ) :
    TauCeti.GradedAlgebra.quotientPiece 𝒜 I n →ₗ[k]
      TauCeti.GradedAlgebra.quotientPiece 𝒜 J n :=
  ((Ideal.Quotient.factorₐ k hIJ).toLinearMap.domRestrict
      (TauCeti.GradedAlgebra.quotientPiece 𝒜 I n)).codRestrict
    (TauCeti.GradedAlgebra.quotientPiece 𝒜 J n) fun x ↦ by
      obtain ⟨a, ha, hxa⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp x.property
      change Ideal.Quotient.factorₐ k hIJ x.val ∈ TauCeti.GradedAlgebra.quotientPiece 𝒜 J n
      rw [← hxa]
      change Ideal.Quotient.mk J a ∈ TauCeti.GradedAlgebra.quotientPiece 𝒜 J n
      exact TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 J ha

omit [GradedAlgebra 𝒜] in
private lemma quotientPieceFactorMap_surjective (I J : Ideal A) (hIJ : I ≤ J) (n : ℕ) :
    Function.Surjective (quotientPieceFactorMap 𝒜 I J hIJ n) := by
  intro y
  obtain ⟨a, ha, hya⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 J).mp y.property
  refine ⟨⟨Ideal.Quotient.mk I a, TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I ha⟩, ?_⟩
  apply Subtype.ext
  simpa [quotientPieceFactorMap] using hya

omit [GradedAlgebra 𝒜] in
private lemma mem_ker_quotientPieceFactorMap_iff {I J : Ideal A} (hIJ : I ≤ J) {n : ℕ}
    {x : TauCeti.GradedAlgebra.quotientPiece 𝒜 I n} {a : A}
    (hxa : Ideal.Quotient.mk I a = x.val) :
    x ∈ LinearMap.ker (quotientPieceFactorMap 𝒜 I J hIJ n) ↔ a ∈ J := by
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  change Ideal.Quotient.factorₐ k hIJ x.val = 0 ↔ a ∈ J
  rw [← hxa]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- Degreewise dimension identity for the colon-ideal recurrence in degrees `d + m`:
`dim_k (A / (I + (u)))_{d + m} + dim_k (A / (I : u))_m = dim_k (A / I)_{d + m}`. -/
theorem finrank_quotientPiece_add_eq_colon_add_sup [∀ n, Module.Finite k (𝒜 n)]
    {I : Ideal A} (hI : I.IsHomogeneous 𝒜) {u : A} {d : ℕ} (hu : u ∈ 𝒜 d) (m : ℕ) :
    Module.finrank k
        (TauCeti.GradedAlgebra.quotientPiece 𝒜 (I ⊔ Ideal.span {u}) (d + m)) +
      Module.finrank k
        (TauCeti.GradedAlgebra.quotientPiece 𝒜 (I.colon ({u} : Set A)) m) =
      Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 I (d + m)) := by
  -- Step 1: Construct multiplication by `u` and the two canonical quotient projections.
  have hleColon : I ≤ I.colon ({u} : Set A) := fun x hx ↦
    Submodule.mem_colon_singleton.mpr
      (by simpa [smul_eq_mul, mul_comm] using Ideal.mul_mem_left I u hx)
  let μ : TauCeti.GradedAlgebra.quotientPiece 𝒜 I m →ₗ[k]
      TauCeti.GradedAlgebra.quotientPiece 𝒜 I (d + m) :=
    ((LinearMap.mulLeft k (Ideal.Quotient.mk I u)).domRestrict
        (TauCeti.GradedAlgebra.quotientPiece 𝒜 I m)).codRestrict
      (TauCeti.GradedAlgebra.quotientPiece 𝒜 I (d + m)) fun x ↦
        TauCeti.GradedAlgebra.mul_mem_quotientPiece 𝒜 I
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hu) x.property
  let φ := quotientPieceFactorMap 𝒜 I (I.colon ({u} : Set A)) hleColon m
  let ψ := quotientPieceFactorMap 𝒜 I (I ⊔ Ideal.span {u}) le_sup_left (d + m)
  -- Step 2: Identify `ker μ = ker φ` and `ker ψ = range μ`.
  have hker : LinearMap.ker μ = LinearMap.ker φ := by
    ext x
    obtain ⟨a, _, hxa⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp x.property
    rw [mem_ker_quotientPieceFactorMap_iff 𝒜 hleColon hxa, LinearMap.mem_ker, Subtype.ext_iff]
    change Ideal.Quotient.mk I u * x.val = 0 ↔ a ∈ I.colon ({u} : Set A)
    rw [← hxa, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_colon_singleton,
      smul_eq_mul, mul_comm]
  have hkerψ : LinearMap.ker ψ = LinearMap.range μ := by
    ext y
    obtain ⟨z, hz, hyz⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp y.property
    rw [mem_ker_quotientPieceFactorMap_iff 𝒜 le_sup_left hyz, LinearMap.mem_range]
    refine ⟨fun hzmem ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · rw [Submodule.mem_sup] at hzmem
      obtain ⟨b, hb, w, hw, hbw⟩ := hzmem
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hw
      have hproj := congrArg (GradedRing.proj 𝒜 (d + m)) hbw
      rw [map_add, add_comm d m, mul_comm u q, proj_mul_of_right_mem 𝒜 hu q m,
        ← add_comm d m, GradedRing.proj_apply, GradedRing.proj_apply, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_same 𝒜 hz] at hproj
      refine ⟨⟨Ideal.Quotient.mk I (GradedRing.proj 𝒜 m q),
        TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I
          (DirectSum.decompose 𝒜 q m).property⟩, Subtype.ext ?_⟩
      change Ideal.Quotient.mk I u * Ideal.Quotient.mk I (GradedRing.proj 𝒜 m q) = y.val
      rw [← hyz, ← hproj, map_add, ← map_mul, GradedRing.proj_apply,
        mul_comm u _, Ideal.Quotient.eq_zero_iff_mem.mpr (hI (d + m) hb), zero_add]
    · obtain ⟨a, _, hxa⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp x.property
      have hmux : (μ x).val = Ideal.Quotient.mk I u * x.val := rfl
      have hyeq : Ideal.Quotient.mk I z = Ideal.Quotient.mk I (u * a) := by
        rw [hyz, ← hx, hmux, ← hxa, map_mul]
      have hsub : z - u * a ∈ I := Ideal.Quotient.eq.mp hyeq
      have hua : u * a ∈ Ideal.span {u} := Ideal.mem_span_singleton.mpr ⟨a, rfl⟩
      simpa using Ideal.add_mem _ (Ideal.mem_sup_left hsub) (Ideal.mem_sup_right hua)
  -- Step 3: Apply rank-nullity to `μ`, `φ`, and `ψ`.
  have hrk_μ := LinearMap.finrank_range_add_finrank_ker μ
  have hrk_φ := LinearMap.finrank_range_add_finrank_ker φ
  have hrk_ψ := LinearMap.finrank_range_add_finrank_ker ψ
  have hφ_range : LinearMap.range φ = ⊤ :=
    LinearMap.range_eq_top.mpr (quotientPieceFactorMap_surjective 𝒜 I _ hleColon m)
  have hψ_range : LinearMap.range ψ = ⊤ :=
    LinearMap.range_eq_top.mpr (quotientPieceFactorMap_surjective 𝒜 I _ le_sup_left (d + m))
  rw [hφ_range, finrank_top] at hrk_φ
  rw [hψ_range, finrank_top, hkerψ] at hrk_ψ
  rw [hker] at hrk_μ
  omega

/-- Below degree `d`, quotienting further by a degree-`d` homogeneous element preserves the
dimension of every homogeneous component. -/
theorem finrank_quotientPiece_sup_singleton_of_lt {I : Ideal A} (hI : I.IsHomogeneous 𝒜)
    {u : A} {d : ℕ} (hu : u ∈ 𝒜 d) {n : ℕ} (hn : n < d) :
    Module.finrank k
        (TauCeti.GradedAlgebra.quotientPiece 𝒜 (I ⊔ Ideal.span {u}) n) =
      Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 I n) := by
  let ψ := quotientPieceFactorMap 𝒜 I (I ⊔ Ideal.span {u}) le_sup_left n
  have hbij : Function.Bijective ψ := by
    refine ⟨(LinearMap.ker_eq_bot).mp ?_,
      quotientPieceFactorMap_surjective 𝒜 I (I ⊔ Ideal.span {u}) le_sup_left n⟩
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨z, hz, hyz⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp y.property
    rw [mem_ker_quotientPieceFactorMap_iff 𝒜 le_sup_left hyz, Submodule.mem_sup] at hy
    obtain ⟨b, hb, w, hw, hbw⟩ := hy
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hw
    have hproj := congrArg (GradedRing.proj 𝒜 n) hbw
    rw [map_add, mul_comm u q, proj_mul_of_right_mem_of_lt 𝒜 hu q hn, add_zero,
      GradedRing.proj_apply, GradedRing.proj_apply,
      DirectSum.decompose_of_mem_same 𝒜 hz] at hproj
    rw [Submodule.mem_bot, Subtype.ext_iff, Submodule.coe_zero, ← hyz, ← hproj]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI n hb)
  exact (LinearEquiv.ofBijective ψ hbij).finrank_eq.symm

/-- **Exact colon-ideal Hilbert-series recurrence**: for any homogeneous ideal `I` of a locally
finite `ℕ`-graded `k`-algebra `A` and any homogeneous element `u ∈ 𝒜 d`,
`Hilb(A / I, t) = t^d * Hilb(A / (I : u), t) + Hilb(A / (I + (u)), t)`. -/
theorem hilbertSeries_quotientPiece_eq_X_pow_mul_colon_add_sup
    [∀ n, Module.Finite k (𝒜 n)] {I : Ideal A} (hI : I.IsHomogeneous 𝒜)
    {u : A} {d : ℕ} (hu : u ∈ 𝒜 d) :
    hilbertSeries k (TauCeti.GradedAlgebra.quotientPiece 𝒜 I) =
      PowerSeries.X ^ d *
          hilbertSeries k (TauCeti.GradedAlgebra.quotientPiece 𝒜 (I.colon ({u} : Set A))) +
        hilbertSeries k (TauCeti.GradedAlgebra.quotientPiece 𝒜 (I ⊔ Ideal.span {u})) := by
  ext n
  rw [map_add, coeff_hilbertSeries, mul_comm (PowerSeries.X ^ d), PowerSeries.coeff_mul_X_pow']
  split_ifs with hdn
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hdn
    rw [Nat.add_sub_cancel_left, coeff_hilbertSeries, coeff_hilbertSeries]
    exact_mod_cast (finrank_quotientPiece_add_eq_colon_add_sup 𝒜 hI hu m).symm.trans
      (add_comm _ _)
  · rw [zero_add, coeff_hilbertSeries]
    exact_mod_cast
      (finrank_quotientPiece_sup_singleton_of_lt 𝒜 hI hu (Nat.lt_of_not_ge hdn)).symm

end ColonRecurrence

/-! ### Quotients by Weakly Regular Sequences on Homogeneous Quotients -/

section QuotientRegularSequence

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
  (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

/-- **Quotient Hilbert series by a regular sequence modulo `I`**: if `I` is homogeneous and
`u₁ + I, …, uᵣ + I` is an `(A ⧸ I)`-weakly regular sequence of homogeneous elements of degrees
`d₁, …, dᵣ`, then `Hilb(A / (I + (u₁, …, uᵣ)), t) = Hilb(A / I, t) * ∏ᵢ (1 - t^{dᵢ})`. -/
theorem hilbertSeries_quotientPiece_sup_ofList_of_isWeaklyRegular
    [∀ n, Module.Finite k (𝒜 n)] {I : Ideal A} (hI : I.IsHomogeneous 𝒜)
    (fs : List (A × ℕ)) (hhom : ∀ p ∈ fs, p.1 ∈ 𝒜 p.2)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (A ⧸ I)
      (fs.map fun p ↦ Ideal.Quotient.mk I p.1)) :
    hilbertSeries k
        (TauCeti.GradedAlgebra.quotientPiece 𝒜 (I ⊔ Ideal.ofList (fs.map Prod.fst))) =
      hilbertSeries k (TauCeti.GradedAlgebra.quotientPiece 𝒜 I) *
        (fs.map fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod := by
  let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 I
  let instQ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
  let fs' : List ((A ⧸ I) × ℕ) := fs.map fun p ↦ (Ideal.Quotient.mk I p.1, p.2)
  have hfs'_fst : fs'.map Prod.fst = fs.map fun p ↦ Ideal.Quotient.mk I p.1 := by
    simp [fs', List.map_map, Function.comp_def]
  have hhom' : ∀ q ∈ fs', q.1 ∈ ℬ q.2 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I (hhom p hp)
  have hmk := TauCeti.GradedAlgebra.mk_finrank_quotientPiece_of_isWeaklyRegular (S := ℤ) ℬ fs'
    hhom' (by rwa [hfs'_fst])
  have hprod : (fs'.map fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod =
      (fs.map fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod := by
    simp [fs', List.map_map, Function.comp_def]
  have hofList : Ideal.ofList (fs'.map Prod.fst) =
      (Ideal.ofList (fs.map Prod.fst)).map (Ideal.Quotient.mkₐ k I) := by
    rw [Ideal.map_ofList, hfs'_fst, List.map_map]
    rfl
  have hdim (n : ℕ) :
      Module.finrank k
          (TauCeti.GradedAlgebra.quotientPiece ℬ (Ideal.ofList (fs'.map Prod.fst)) n) =
        Module.finrank k
          (TauCeti.GradedAlgebra.quotientPiece 𝒜 (I ⊔ Ideal.ofList (fs.map Prod.fst)) n) := by
    rw [hofList]
    have hmap := TauCeti.GradedAlgebra.map_quotientPiece_quotientPiece 𝒜 I
      (Ideal.ofList (fs.map Prod.fst)) n
    let e := (DoubleQuot.quotQuotEquivQuotSupₐ k I (Ideal.ofList (fs.map Prod.fst))).toLinearEquiv
    exact (e.finrank_map_eq _).symm.trans (congrArg
      (fun q : Submodule k (A ⧸ (I ⊔ Ideal.ofList (fs.map Prod.fst))) ↦ Module.finrank k q) hmap)
  simp_rw [hdim, hprod] at hmk
  simpa only [hilbertSeries_def] using hmk

end QuotientRegularSequence

end GradedAlgebra

namespace MvPolynomial

/-! ### Polynomial-Ring Specializations and Multivariate Hilbert Series -/

section PolynomialAndRegular

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Colon-ideal Hilbert-series recurrence in a finite-variable polynomial ring `MvPolynomial σ k`.
-/
theorem hilbertSeries_quotient_eq_X_pow_mul_colon_add_sup
    {k σ : Type*} [Field k] [Finite σ]
    {I : Ideal (MvPolynomial σ k)} (hI : I.IsHomogeneous (homogeneousSubmodule σ k))
    {u : MvPolynomial σ k} {d : ℕ} (hu : u.IsHomogeneous d) :
    GradedAlgebra.hilbertSeries k
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ k) I) =
      PowerSeries.X ^ d *
          GradedAlgebra.hilbertSeries k
            (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ k)
              (I.colon ({u} : Set (MvPolynomial σ k)))) +
        GradedAlgebra.hilbertSeries k
          (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ k)
            (I ⊔ Ideal.span {u})) := by
  exact GradedAlgebra.hilbertSeries_quotientPiece_eq_X_pow_mul_colon_add_sup
    (homogeneousSubmodule σ k) hI ((mem_homogeneousSubmodule d u).mpr hu)

/-- Hilbert series of `k[σ] / (u₁, …, uᵣ)` for a homogeneous weakly regular sequence
`u₁, …, uᵣ` in `MvPolynomial σ k`. -/
theorem hilbertSeries_quotient_idealOfList_of_isWeaklyRegular
    {k σ : Type*} [Field k] [Finite σ] (fs : List (MvPolynomial σ k × ℕ))
    (hhom : ∀ p ∈ fs, p.1.IsHomogeneous p.2)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ k) (fs.map Prod.fst)) :
    GradedAlgebra.hilbertSeries k
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ k)
          (Ideal.ofList (fs.map Prod.fst))) =
      GradedAlgebra.hilbertSeries k (homogeneousSubmodule σ k) *
        (fs.map fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod := by
  have hmk := TauCeti.GradedAlgebra.mk_finrank_quotientPiece_of_isWeaklyRegular (S := ℤ)
    (homogeneousSubmodule σ k) fs (fun p hp ↦ (mem_homogeneousSubmodule p.2 p.1).mpr (hhom p hp))
    hreg
  simpa only [GradedAlgebra.hilbertSeries_def] using hmk

/-- Hilbert series of `k[σ] / (I + (u₁, …, uᵣ))` for a homogeneous ideal `I` and a sequence
`u₁, …, uᵣ` whose residue classes form a weakly regular sequence modulo `I`. -/
theorem hilbertSeries_quotient_sup_idealOfList_of_isWeaklyRegular
    {k σ : Type*} [Field k] [Finite σ]
    {I : Ideal (MvPolynomial σ k)} (hI : I.IsHomogeneous (homogeneousSubmodule σ k))
    (fs : List (MvPolynomial σ k × ℕ)) (hhom : ∀ p ∈ fs, p.1.IsHomogeneous p.2)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ k ⧸ I)
      (fs.map fun p ↦ Ideal.Quotient.mk I p.1)) :
    GradedAlgebra.hilbertSeries k
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ k)
          (I ⊔ Ideal.ofList (fs.map Prod.fst))) =
      GradedAlgebra.hilbertSeries k
          (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ k) I) *
        (fs.map fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod := by
  exact GradedAlgebra.hilbertSeries_quotientPiece_sup_ofList_of_isWeaklyRegular
    (homogeneousSubmodule σ k) hI fs
    (fun p hp ↦ (mem_homogeneousSubmodule p.2 p.1).mpr (hhom p hp)) hreg

private lemma one_sub_X_pow_mul_mk_multichoose (m : ℕ) :
    (1 - PowerSeries.X : PowerSeries ℤ) ^ m *
      PowerSeries.mk (fun n ↦ (m.multichoose n : ℤ)) = 1 := by
  induction m with
  | zero =>
    ext n
    cases n with
    | zero => simp
    | succ n => simp
  | succ m ih =>
    have hstep : (1 - PowerSeries.X : PowerSeries ℤ) *
        PowerSeries.mk (fun n ↦ ((m + 1).multichoose n : ℤ)) =
        PowerSeries.mk (fun n ↦ (m.multichoose n : ℤ)) := by
      ext n
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      cases n with
      | zero => simp
      | succ n =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
        have hrec : (m + 1).multichoose (n + 1) = m.multichoose (n + 1) + (m + 1).multichoose n :=
          Nat.multichoose_succ_succ m n
        have hcast := congrArg (fun a : ℕ ↦ (a : ℤ)) hrec
        push_cast at hcast
        linarith
    rw [pow_succ, mul_assoc, hstep, ih]

private lemma invOfUnit_mul_one_sub_X :
    PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1 * (1 - PowerSeries.X) = 1 :=
  PowerSeries.invOfUnit_mul _ 1 (by simp)

private lemma mk_multichoose_eq_invOfUnit_pow (m : ℕ) :
    PowerSeries.mk (fun n ↦ (m.multichoose n : ℤ)) =
      PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1 ^ m := by
  have hunit : PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1 ^ m *
      (1 - PowerSeries.X) ^ m = 1 := by
    rw [← mul_pow, invOfUnit_mul_one_sub_X, one_pow]
  have hmul := congrArg (· * PowerSeries.mk (fun n ↦ (m.multichoose n : ℤ))) hunit
  rw [one_mul, mul_assoc, one_sub_X_pow_mul_mk_multichoose, mul_one] at hmul
  exact hmul.symm

/-- **Polynomial-ring Hilbert series**: for any field `k` and finite variable type `σ`,
`Hilb(k[σ], t) * (1 - t)^|σ| = 1`. -/
theorem hilbertSeries_mvPolynomial_mul_one_sub_X_pow (k σ : Type*) [Field k] [Finite σ] :
    GradedAlgebra.hilbertSeries k (homogeneousSubmodule σ k) *
      (1 - PowerSeries.X : PowerSeries ℤ) ^ Nat.card σ = 1 := by
  cases nonempty_fintype σ
  rw [Nat.card_eq_fintype_card, GradedAlgebra.hilbertSeries_def]
  simp_rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose]
  rw [mul_comm]
  exact one_sub_X_pow_mul_mk_multichoose (Fintype.card σ)

/-- Explicit power-series form of the polynomial-ring Hilbert series:
`Hilb(k[σ], t) = (1 - t)^{-|σ|}`. -/
theorem hilbertSeries_mvPolynomial_eq_invOfUnit_pow (k σ : Type*) [Field k] [Finite σ] :
    GradedAlgebra.hilbertSeries k (homogeneousSubmodule σ k) =
      PowerSeries.invOfUnit (1 - PowerSeries.X : PowerSeries ℤ) 1 ^ Nat.card σ := by
  cases nonempty_fintype σ
  rw [Nat.card_eq_fintype_card, GradedAlgebra.hilbertSeries_def]
  simp_rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose]
  exact mk_multichoose_eq_invOfUnit_pow (Fintype.card σ)

/-- Fraction-free Hilbert series of a complete intersection `k[σ] / (u₁, …, uᵣ)`:
`Hilb(k[σ] / (u₁, …, uᵣ), t) * (1 - t)^|σ| = ∏ᵢ (1 - t^{dᵢ})`. -/
theorem hilbertSeries_quotient_idealOfList_mul_one_sub_X_pow
    {k σ : Type*} [Field k] [Finite σ] (fs : List (MvPolynomial σ k × ℕ))
    (hhom : ∀ p ∈ fs, p.1.IsHomogeneous p.2)
    (hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial σ k) (fs.map Prod.fst)) :
    GradedAlgebra.hilbertSeries k
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule σ k)
          (Ideal.ofList (fs.map Prod.fst))) *
        (1 - PowerSeries.X : PowerSeries ℤ) ^ Nat.card σ =
      (fs.map fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod := by
  rw [hilbertSeries_quotient_idealOfList_of_isWeaklyRegular fs hhom hreg, mul_right_comm,
    hilbertSeries_mvPolynomial_mul_one_sub_X_pow, one_mul]

end PolynomialAndRegular

/-! ### Stanley–Reisner Hilbert Series and h-Vector Formula -/

section StanleyReisnerHilbert

private lemma faceTruncate_mem_homogeneousSubmodule {k V : Type*} [CommRing k]
    {F : LowerSet (Set V)} {n : ℕ} {f : MvPolynomial V k}
    (hf : f ∈ homogeneousSubmodule V k n) :
    faceTruncate k F f ∈ homogeneousSubmodule V k n := by
  rw [mem_homogeneousSubmodule] at hf ⊢
  intro m hm
  by_cases hmF : (m.support : Set V) ∈ F
  · rw [coeff_faceTruncate_of_mem k f hmF] at hm
    exact hf hm
  · exact absurd (coeff_faceTruncate_of_notMem k f hmF) hm

private noncomputable def stanleyReisnerQuotientPieceEquivFinsupp
    (k : Type*) [CommRing k] {V : Type*} (Δ : LowerSet (Finset V)) (n : ℕ) :
    TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule V k)
        (stanleyReisnerIdeal k Δ.toSetLowerSet) n ≃ₗ[k]
      ({m : V →₀ ℕ // m.support ∈ Δ ∧ m.degree = n} →₀ k) := by
  -- Step 1: Map the degree-`n` piece into face-supported polynomials of degree `n`.
  let S : Set (V →₀ ℕ) := {m : V →₀ ℕ | m.support ∈ Δ ∧ m.degree = n}
  let toSupp :
      TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule V k)
          (stanleyReisnerIdeal k Δ.toSetLowerSet) n →ₗ[k]
        AddMonoidAlgebra.supported k k S :=
    { toFun := fun x ↦
        ⟨(stanleyReisnerLinearEquiv k Δ.toSetLowerSet x.val : MvPolynomial V k), by
          rw [AddMonoidAlgebra.mem_supported]
          obtain ⟨f, hf, hfx⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff
            (homogeneousSubmodule V k) (stanleyReisnerIdeal k Δ.toSetLowerSet)).mp x.property
          have hmk : x.val = stanleyReisnerMk k Δ.toSetLowerSet f := by
            rw [← hfx, stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk]
          have hval : (stanleyReisnerLinearEquiv k Δ.toSetLowerSet x.val : MvPolynomial V k) =
              faceTruncate k Δ.toSetLowerSet f := by
            rw [hmk, coe_stanleyReisnerLinearEquiv_mk]
          intro m hm
          rw [hval] at hm
          have hsupp : (m.support : Set V) ∈ Δ.toSetLowerSet :=
            (mem_faceSupportedSubmodule_iff k).mp
              (faceTruncate_mem_faceSupportedSubmodule k Δ.toSetLowerSet f) m hm
          have hdeg : m.degree = n := by
            have hw := (mem_homogeneousSubmodule n _).mp
              (faceTruncate_mem_homogeneousSubmodule hf) (mem_support_iff.mp hm)
            rw [Finsupp.degree_eq_weight_one]
            exact hw
          exact ⟨LowerSet.mem_toSetLowerSet_coe.mp hsupp, hdeg⟩⟩
      map_add' := fun x y ↦ Subtype.ext (by simp)
      map_smul' := fun c x ↦ Subtype.ext (by simp) }
  -- Step 2: Construct the inverse quotient projection from `AddMonoidAlgebra.supported k k S`.
  let invSupp :
      AddMonoidAlgebra.supported k k S →ₗ[k]
        TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule V k)
          (stanleyReisnerIdeal k Δ.toSetLowerSet) n :=
    { toFun := fun g ↦
        ⟨stanleyReisnerMk k Δ.toSetLowerSet g.val, by
          rw [stanleyReisnerMk_def, Ideal.Quotient.mkₐ_eq_mk]
          refine TauCeti.GradedAlgebra.mk_mem_quotientPiece (homogeneousSubmodule V k) _ ?_
          rw [mem_homogeneousSubmodule]
          intro m hm
          have hdeg := ((AddMonoidAlgebra.mem_supported.mp g.property) (mem_support_iff.mpr hm)).2
          rw [Finsupp.degree_eq_weight_one] at hdeg
          exact hdeg⟩
      map_add' := fun g h ↦ Subtype.ext (by simp)
      map_smul' := fun c g ↦ Subtype.ext (by simp) }
  -- Step 3: Verify mutual inverses and compose with `AddMonoidAlgebra.supportedEquivFinsupp`.
  have hleft : ∀ x, invSupp (toSupp x) = x := fun x ↦ Subtype.ext <| by
    change stanleyReisnerMk k Δ.toSetLowerSet
        (stanleyReisnerLinearEquiv k Δ.toSetLowerSet x.val : MvPolynomial V k) = x.val
    rw [← stanleyReisnerLinearEquiv_symm_apply, LinearEquiv.symm_apply_apply]
  have hright : ∀ g, toSupp (invSupp g) = g := fun g ↦ Subtype.ext <| by
    change (stanleyReisnerLinearEquiv k Δ.toSetLowerSet
        (stanleyReisnerMk k Δ.toSetLowerSet g.val) : MvPolynomial V k) = g.val
    rw [coe_stanleyReisnerLinearEquiv_mk]
    refine faceTruncate_eq_self_of_mem k ?_
    rw [mem_faceSupportedSubmodule_iff]
    intro m hm
    exact LowerSet.mem_toSetLowerSet_coe.mpr ((AddMonoidAlgebra.mem_supported.mp g.property) hm).1
  let e₁ : TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule V k)
        (stanleyReisnerIdeal k Δ.toSetLowerSet) n ≃ₗ[k]
      AddMonoidAlgebra.supported k k S :=
    { toLinearMap := toSupp
      invFun := invSupp
      left_inv := hleft
      right_inv := hright }
  exact e₁.trans (AddMonoidAlgebra.supportedEquivFinsupp S)

private noncomputable def supportFaceEquivSigma {V : Type*} [Fintype V]
    (Δ : LowerSet (Finset V)) (n : ℕ) :
    {m : V →₀ ℕ // m.support ∈ Δ ∧ m.degree = n} ≃
      (σ : Δ.facesFinset) × {m : V →₀ ℕ // m.support = σ.val ∧ m.degree = n} where
  toFun m := ⟨⟨m.val.support, LowerSet.mem_facesFinset.mpr m.property.1⟩, ⟨m.val, rfl,
      m.property.2⟩⟩
  invFun p := ⟨p.2.val, by rw [p.2.property.1]; exact LowerSet.mem_facesFinset.mp p.1.property,
      p.2.property.2⟩
  left_inv _ := rfl
  right_inv | ⟨⟨_, _⟩, ⟨_, rfl, _⟩⟩ => rfl

private noncomputable def shiftUpFinsupp {V : Type*} (σ : Finset V) (m' : ↥σ →₀ ℕ) : V →₀ ℕ := by
  classical
  exact Finsupp.onFinset σ (fun v ↦ if hv : v ∈ σ then m' ⟨v, hv⟩ + 1 else 0)
    (fun v hv ↦ by simp only [ne_eq, dite_eq_right_iff, not_forall] at hv; exact hv.1)

private lemma support_shiftUpFinsupp {V : Type*} (σ : Finset V) (m' : ↥σ →₀ ℕ) :
    (shiftUpFinsupp σ m').support = σ := by
  classical
  ext v
  simp only [shiftUpFinsupp, Finsupp.mem_support_iff, Finsupp.onFinset_apply]
  split_ifs with hv <;> simp [hv]

private noncomputable def finsuppSupportEqEquiv {V : Type*} (σ : Finset V) (n : ℕ) :
    {m : V →₀ ℕ // m.support = σ ∧ m.degree = n} ≃
      {m' : ↥σ →₀ ℕ // m'.degree + σ.card = n} where
  toFun m :=
    ⟨Finsupp.equivFunOnFinite.symm fun v : ↥σ ↦ m.val v.val - 1, by
      have hsub : ∀ v ∈ σ, 1 ≤ m.val v := fun v hv ↦
        Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (m.property.1.symm ▸ hv)))
      have hfn (v : ↥σ) :
          (Finsupp.equivFunOnFinite.symm fun w : ↥σ ↦ m.val w.val - 1) v = m.val v.val - 1 := by
        rw [← Finsupp.equivFunOnFinite_apply, Equiv.apply_symm_apply]
      have hdeg : (Finsupp.equivFunOnFinite.symm fun v : ↥σ ↦ m.val v.val - 1).degree + σ.card =
          ∑ v : ↥σ, ((m.val v.val - 1) + 1) := by
        rw [Finsupp.degree_eq_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_coe, smul_eq_mul, mul_one]
        simp_rw [hfn]
      rw [hdeg]
      calc
        ∑ v : ↥σ, ((m.val v.val - 1) + 1) = ∑ v : ↥σ, m.val v.val :=
          Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hsub v.val v.property)
        _ = ∑ v ∈ σ, m.val v := Finset.sum_coe_sort σ (fun v ↦ m.val v)
        _ = ∑ v ∈ m.val.support, m.val v := by rw [m.property.1]
        _ = m.val.degree := rfl
        _ = n := m.property.2⟩
  invFun m' :=
    ⟨shiftUpFinsupp σ m'.val, support_shiftUpFinsupp σ m'.val, by
      classical
      change (∑ v ∈ (shiftUpFinsupp σ m'.val).support, shiftUpFinsupp σ m'.val v) = n
      rw [support_shiftUpFinsupp]
      calc
        ∑ v ∈ σ, shiftUpFinsupp σ m'.val v
          = ∑ v : ↥σ, (m'.val v + 1) := by
            rw [← Finset.sum_coe_sort σ]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            simp [shiftUpFinsupp, Finsupp.onFinset_apply, v.property]
        _ = (∑ v : ↥σ, m'.val v) + σ.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_coe, smul_eq_mul, mul_one]
        _ = m'.val.degree + σ.card := by rw [Finsupp.degree_eq_sum]
        _ = n := m'.property⟩
  left_inv m := by
    apply Subtype.ext
    ext v
    classical
    simp only [shiftUpFinsupp, Finsupp.onFinset_apply]
    split_ifs with hv
    · have hfn : (Finsupp.equivFunOnFinite.symm fun w : ↥σ ↦ m.val w.val - 1) ⟨v, hv⟩ =
          m.val v - 1 := by
        rw [← Finsupp.equivFunOnFinite_apply, Equiv.apply_symm_apply]
      rw [hfn]
      exact Nat.sub_add_cancel
        (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
            (m.property.1.symm ▸ hv))))
    · exact (Finsupp.notMem_support_iff.mp (m.property.1.symm ▸ hv)).symm
  right_inv m' := by
    apply Subtype.ext
    ext v
    classical
    rw [← Finsupp.equivFunOnFinite_apply, Equiv.apply_symm_apply]
    simp [shiftUpFinsupp, Finsupp.onFinset_apply, v.property]

private lemma finite_finsuppSupportEq {V : Type*} (σ : Finset V) (n : ℕ) :
    Finite {m : V →₀ ℕ // m.support = σ ∧ m.degree = n} := by
  have : Finite {m' : ↥σ →₀ ℕ // m'.degree + σ.card = n} := by
    classical
    by_cases hcn : σ.card ≤ n
    · let e : {m' : ↥σ →₀ ℕ // m'.degree + σ.card = n} ≃
          (Finset.univ.finsuppAntidiag (n - σ.card) : Finset (↥σ →₀ ℕ)) :=
        { toFun := fun m' ↦ ⟨m'.val, by
            rw [Finset.mem_finsuppAntidiag]
            refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
            have h := m'.property
            rw [Finsupp.degree_eq_sum] at h
            change (∑ x : ↥σ, m'.val x) = n - σ.card
            omega⟩
          invFun := fun m' ↦ ⟨m'.val, by
            have hm := (Finset.mem_finsuppAntidiag.mp m'.property).1
            rw [Finsupp.degree_eq_sum]
            change (∑ x : ↥σ, m'.val x) + σ.card = n
            rw [hm]
            omega⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact Finite.of_equiv _ e.symm
    · have : IsEmpty {m' : ↥σ →₀ ℕ // m'.degree + σ.card = n} := ⟨fun m' ↦ by
        have := m'.property; omega⟩
      infer_instance
  exact Finite.of_equiv _ (finsuppSupportEqEquiv σ n).symm

private lemma natCard_finsuppSupportEq {V : Type*} (σ : Finset V) (n : ℕ) :
    (Nat.card {m : V →₀ ℕ // m.support = σ ∧ m.degree = n} : ℤ) =
      PowerSeries.coeff n
        (PowerSeries.X ^ σ.card * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 ^ σ.card) := by
  rw [Nat.card_congr (finsuppSupportEqEquiv σ n), mul_comm (PowerSeries.X ^ σ.card),
    PowerSeries.coeff_mul_X_pow']
  split_ifs with hcn
  · let e : {m' : ↥σ →₀ ℕ // m'.degree + σ.card = n} ≃
        {m' : ↥σ →₀ ℕ | m'.degree = n - σ.card} :=
      { toFun := fun m' ↦ ⟨m'.val, by change m'.val.degree = n - σ.card; have := m'.property; omega⟩
        invFun := fun m' ↦ ⟨m'.val, by have h : m'.val.degree = n - σ.card := m'.property; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, ← TauCeti.finrank_homogeneousSubmodule ↥σ ℚ (n - σ.card),
      TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_coe,
      ← mk_multichoose_eq_invOfUnit_pow, PowerSeries.coeff_mk]
  · have : IsEmpty {m' : ↥σ →₀ ℕ // m'.degree + σ.card = n} := ⟨fun m' ↦ by
      have := m'.property; omega⟩
    simp [Nat.card_of_isEmpty]

private lemma finrank_quotientPiece_stanleyReisnerIdeal_eq_sum
    (k : Type*) [Field k] {V : Type*} [Fintype V] (Δ : LowerSet (Finset V)) (n : ℕ) :
    (Module.finrank k (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule V k)
        (stanleyReisnerIdeal k Δ.toSetLowerSet) n) : ℤ) =
      ∑ σ ∈ Δ.facesFinset, PowerSeries.coeff n
        ((PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) ^ σ.card) := by
  have : ∀ σ : Δ.facesFinset, Finite {m : V →₀ ℕ // m.support = σ.val ∧ m.degree = n} :=
    fun σ ↦ finite_finsuppSupportEq σ.val n
  have eBasis := stanleyReisnerQuotientPieceEquivFinsupp k Δ n
  rw [eBasis.finrank_eq, Module.finrank_eq_nat_card_basis (Finsupp.basisSingleOne),
    Nat.card_congr (supportFaceEquivSigma Δ n), Nat.card_sigma, Nat.cast_sum,
    ← Finset.sum_coe_sort Δ.facesFinset]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [natCard_finsuppSupportEq σ.val n, mul_pow]

/-- **Stanley–Reisner Hilbert series (bounded-cardinality form)**: if every face of `Δ` has
cardinality at most `r`, then in `PowerSeries ℤ`
`Hilb(k[Δ], t) = ∑ i ≤ r, f_{i-1}(Δ) * (t / (1 - t))^i`. -/
theorem hilbertSeries_stanleyReisnerRing_of_card_le
    (k : Type*) [Field k] {V : Type*} [Fintype V]
    (Δ : LowerSet (Finset V)) {r : ℕ} (hΔ : ∀ σ ∈ Δ, σ.card ≤ r) :
    GradedAlgebra.hilbertSeries k
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule V k)
          (stanleyReisnerIdeal k Δ.toSetLowerSet)) =
      ∑ i ∈ Finset.range (r + 1),
        (Δ.faceCount i : PowerSeries ℤ) *
          (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) ^ i := by
  ext n
  rw [GradedAlgebra.coeff_hilbertSeries, finrank_quotientPiece_stanleyReisnerIdeal_eq_sum k Δ n,
    map_sum]
  have hgrp := LowerSet.sum_facesFinset_eq_sum_range_of_card_le hΔ
    (fun i ↦ PowerSeries.coeff n
      ((PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1 : PowerSeries ℤ) ^ i))
  rw [hgrp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [nsmul_eq_mul, PowerSeries.coeff_natCast_mul]

/-- **Stanley–Reisner Hilbert series**: for any simplicial complex `Δ : LowerSet (Finset V)` on a
fintype `V`, `Hilb(k[Δ], t) = ∑ i ≤ |V|, f_{i-1}(Δ) * (t / (1 - t))^i`. -/
theorem hilbertSeries_stanleyReisnerRing
    (k : Type*) [Field k] {V : Type*} [Fintype V] (Δ : LowerSet (Finset V)) :
    GradedAlgebra.hilbertSeries k
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule V k)
          (stanleyReisnerIdeal k Δ.toSetLowerSet)) =
      ∑ i ∈ Finset.range (Fintype.card V + 1),
        (Δ.faceCount i : PowerSeries ℤ) *
          (PowerSeries.X * PowerSeries.invOfUnit (1 - PowerSeries.X) 1) ^ i :=
  hilbertSeries_stanleyReisnerRing_of_card_le k Δ fun σ _ ↦ σ.card_le_univ

/-- **Fraction-free Stanley–Reisner Hilbert series**: whenever every face of `Δ` has cardinality
at most `r`,
`Hilb(k[Δ], t) * (1 - t)^r = ∑ i ≤ r, f_{i-1}(Δ) * t^i * (1 - t)^{r - i}`. -/
theorem hilbertSeries_stanleyReisnerRing_mul_one_sub_X_pow
    (k : Type*) [Field k] {V : Type*} [Fintype V]
    (Δ : LowerSet (Finset V)) {r : ℕ} (hΔ : ∀ σ ∈ Δ, σ.card ≤ r) :
    GradedAlgebra.hilbertSeries k
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule V k)
          (stanleyReisnerIdeal k Δ.toSetLowerSet)) *
        (1 - PowerSeries.X) ^ r =
      ∑ i ∈ Finset.range (r + 1),
        (Δ.faceCount i : PowerSeries ℤ) * PowerSeries.X ^ i * (1 - PowerSeries.X) ^ (r - i) := by
  rw [hilbertSeries_stanleyReisnerRing_of_card_le k Δ hΔ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsplit : (1 - PowerSeries.X : PowerSeries ℤ) ^ r =
      (1 - PowerSeries.X) ^ i * (1 - PowerSeries.X) ^ (r - i) := by
    rw [← pow_add, Nat.add_sub_of_le hir]
  rw [mul_assoc, hsplit, mul_pow]
  calc
    (Δ.faceCount i : PowerSeries ℤ) * (PowerSeries.X ^ i *
        PowerSeries.invOfUnit (1 - PowerSeries.X) 1 ^ i *
        ((1 - PowerSeries.X) ^ i * (1 - PowerSeries.X) ^ (r - i)))
      = (Δ.faceCount i : PowerSeries ℤ) * PowerSeries.X ^ i *
          ((PowerSeries.invOfUnit (1 - PowerSeries.X) 1 * (1 - PowerSeries.X)) ^ i *
            (1 - PowerSeries.X) ^ (r - i)) := by rw [mul_pow]; ring
    _ = (Δ.faceCount i : PowerSeries ℤ) * PowerSeries.X ^ i *
          (1 - PowerSeries.X) ^ (r - i) := by rw [invOfUnit_mul_one_sub_X, one_pow, one_mul]

private lemma sum_range_sum_range_succ_eq_sum_Ico {M : Type*} [AddCommMonoid M]
    (r : ℕ) (f : ℕ → ℕ → M) :
    ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (i + 1), f i j =
      ∑ j ∈ Finset.range (r + 1), ∑ i ∈ Finset.Ico j (r + 1), f i j := by
  calc
    ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (i + 1), f i j
      = ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1),
          if j ≤ i then f i j else 0 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [← Finset.sum_filter]
        congr 1; ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
    _ = ∑ j ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (r + 1),
          if j ≤ i then f i j else 0 := Finset.sum_comm
    _ = ∑ j ∈ Finset.range (r + 1), ∑ i ∈ Finset.Ico j (r + 1), f i j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1; ext i; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]; omega

/-- **`h`-vector form of the Stanley–Reisner Hilbert series**: whenever every face of `Δ` has
cardinality at most `r`, `Hilb(k[Δ], t) * (1 - t)^r = ∑ j ≤ r, h_j(Δ; r) * t^j`. -/
theorem hilbertSeries_stanleyReisnerRing_mul_one_sub_X_pow_eq_sum_hVector
    (k : Type*) [Field k] {V : Type*} [Fintype V]
    (Δ : LowerSet (Finset V)) {r : ℕ} (hΔ : ∀ σ ∈ Δ, σ.card ≤ r) :
    GradedAlgebra.hilbertSeries k
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule V k)
          (stanleyReisnerIdeal k Δ.toSetLowerSet)) *
        (1 - PowerSeries.X) ^ r =
      ∑ j ∈ Finset.range (r + 1),
        (Δ.hVector r j : PowerSeries ℤ) * PowerSeries.X ^ j := by
  -- Step 1: Expand face counts via `h`-vector binomial conversion.
  rw [hilbertSeries_stanleyReisnerRing_mul_one_sub_X_pow k Δ hΔ]
  have hrew : ∀ i ∈ Finset.range (r + 1),
      (Δ.faceCount i : PowerSeries ℤ) * PowerSeries.X ^ i * (1 - PowerSeries.X) ^ (r - i) =
        ∑ j ∈ Finset.range (i + 1),
          (Δ.hVector r j : PowerSeries ℤ) * (((r - j).choose (i - j) : PowerSeries ℤ) *
            PowerSeries.X ^ i * (1 - PowerSeries.X) ^ (r - i)) := by
    intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hfc := congrArg (Int.cast : ℤ → PowerSeries ℤ) (Δ.faceCount_eq_sum_hVector hir)
    push_cast at hfc
    rw [hfc, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  -- Step 2: Interchange the `i` and `j` summation order.
  rw [Finset.sum_congr rfl hrew, sum_range_sum_range_succ_eq_sum_Ico]
  -- Step 3: Collapse each inner `i`-sum to `X ^ j` by the binomial theorem.
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Finset.mul_sum]
  congr 1
  have hshift :
      ∑ i ∈ Finset.Ico j (r + 1),
          ((r - j).choose (i - j) : PowerSeries ℤ) *
            PowerSeries.X ^ i * (1 - PowerSeries.X) ^ (r - i) =
        PowerSeries.X ^ j * ∑ m ∈ Finset.range (r - j + 1),
          PowerSeries.X ^ m * (1 - PowerSeries.X) ^ ((r - j) - m) *
            ((r - j).choose m : PowerSeries ℤ) := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    have hlen : r + 1 - j = r - j + 1 := by omega
    rw [hlen]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsub : r - (j + m) = r - j - m := by omega
    rw [Nat.add_sub_cancel_left, pow_add, hsub]
    ring
  rw [hshift, ← add_pow PowerSeries.X (1 - PowerSeries.X) (r - j), add_sub_cancel, one_pow,
    mul_one]

/-- Extracting the `j`-th coefficient of `(1 - t)^r * Hilb(k[Δ], t)` yields `h_j(Δ; r)` for
`j ≤ r` and `0` for `r < j` (whenever all faces of `Δ` have cardinality at most `r`). -/
theorem coeff_hilbertSeries_stanleyReisnerRing_mul_one_sub_X_pow
    (k : Type*) [Field k] {V : Type*} [Fintype V]
    (Δ : LowerSet (Finset V)) {r : ℕ} (hΔ : ∀ σ ∈ Δ, σ.card ≤ r) (j : ℕ) :
    PowerSeries.coeff j
        (GradedAlgebra.hilbertSeries k
            (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule V k)
              (stanleyReisnerIdeal k Δ.toSetLowerSet)) *
          (1 - PowerSeries.X) ^ r) =
      if j ≤ r then Δ.hVector r j else 0 := by
  rw [hilbertSeries_stanleyReisnerRing_mul_one_sub_X_pow_eq_sum_hVector k Δ hΔ, map_sum]
  split_ifs with hjr
  · rw [Finset.sum_eq_single j]
    · rw [PowerSeries.coeff_intCast_mul, PowerSeries.coeff_X_pow_self, mul_one, Int.cast_id]
    · intro i _ hij
      rw [PowerSeries.coeff_intCast_mul, PowerSeries.coeff_X_pow, ite_eq_right hij.symm,
        mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hjr)) hnot
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne : j ≠ i := by omega
    rw [PowerSeries.coeff_intCast_mul, PowerSeries.coeff_X_pow, ite_eq_right hne, mul_zero]

end StanleyReisnerHilbert

/-! ### Combinatorial Krull Dimension of Stanley–Reisner Rings -/

section KrullDimension

private lemma natCard_coe_finset {V : Type*} (σ : Finset V) :
    Nat.card ↥(σ : Set V) = σ.card := by
  rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- **Combinatorial Krull dimension (supremum over faces)**: over a field `k` and `[Finite V]`,
`ringKrullDim (StanleyReisnerRing k Δ.toSetLowerSet) = ⨆ σ ∈ Δ, (σ.card : WithBot ℕ∞)`. -/
theorem ringKrullDim_stanleyReisnerRing_eq_iSup_card
    (k : Type*) [Field k] {V : Type*} [Finite V] (Δ : LowerSet (Finset V)) :
    ringKrullDim (StanleyReisnerRing k Δ.toSetLowerSet) =
      ⨆ σ ∈ Δ, (σ.card : WithBot ℕ∞) := by
  rw [PaperLib.MvPolynomial.ringKrullDim_stanleyReisnerRing_of_field]
  refine le_antisymm (iSup₂_le fun S hS ↦ ?_) (iSup₂_le fun σ hσ ↦ ?_)
  · let σ : Finset V := S.toFinite.toFinset
    have hσS : (σ : Set V) = S := Set.Finite.coe_toFinset _
    have hσΔ : σ ∈ Δ := LowerSet.mem_toSetLowerSet_coe.mp (hσS ▸ hS)
    rw [← hσS, natCard_coe_finset]
    exact le_iSup₂ (f := fun τ (_ : τ ∈ Δ) ↦ (τ.card : WithBot ℕ∞)) σ hσΔ
  · rw [← natCard_coe_finset σ]
    exact le_iSup₂ (f := fun S (_ : S ∈ Δ.toSetLowerSet) ↦ (Nat.card ↥S : WithBot ℕ∞))
      (σ : Set V) (LowerSet.mem_toSetLowerSet_coe.mpr hσ)

/-- **Combinatorial Krull dimension (finite-maximum form)**: when `Δ ≠ ⊥` on a fintype `V`,
`ringKrullDim (StanleyReisnerRing k Δ.toSetLowerSet)` equals the maximum face cardinality
`Δ.facesFinset.sup Finset.card`. -/
theorem ringKrullDim_stanleyReisnerRing_eq_sup_card
    (k : Type*) [Field k] {V : Type*} [Fintype V]
    {Δ : LowerSet (Finset V)} (hΔ : Δ ≠ ⊥) :
    ringKrullDim (StanleyReisnerRing k Δ.toSetLowerSet) =
      ((Δ.facesFinset.sup Finset.card : ℕ) : WithBot ℕ∞) := by
  rw [ringKrullDim_stanleyReisnerRing_eq_iSup_card]
  have hne : Δ.facesFinset.Nonempty :=
    ⟨∅, LowerSet.mem_facesFinset.mpr (LowerSet.empty_mem_finset_iff_ne_bot.mpr hΔ)⟩
  obtain ⟨σ₀, hσ₀_mem, hσ₀_eq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  refine le_antisymm (iSup₂_le fun σ hσ ↦ ?_) ?_
  · have hle : σ.card ≤ Δ.facesFinset.sup Finset.card :=
      Finset.le_sup (LowerSet.mem_facesFinset.mpr hσ)
    exact_mod_cast hle
  · rw [hσ₀_eq]
    exact le_iSup₂ (f := fun σ (_ : σ ∈ Δ) ↦ (σ.card : WithBot ℕ∞))
      σ₀ (LowerSet.mem_facesFinset.mp hσ₀_mem)

/-- For any nonempty complex `Δ ≠ ⊥`, let `d = Δ.facesFinset.sup Finset.card` be the Krull
dimension of `k[Δ]`; then `∑ j ≤ d, Δ.hVector d j = Δ.faceCount d > 0`, confirming that
`(1 - t)^d` is the exact denominator power of `Hilb(k[Δ], t)`. -/
theorem sum_hVector_dim_pos_of_ne_bot {V : Type*} [Fintype V]
    {Δ : LowerSet (Finset V)} (hΔ : Δ ≠ ⊥) :
    let d := Δ.facesFinset.sup Finset.card
    ∑ j ∈ Finset.range (d + 1), Δ.hVector d j = (Δ.faceCount d : ℤ) ∧ 0 < Δ.faceCount d := by
  intro d
  have hne : Δ.facesFinset.Nonempty :=
    ⟨∅, LowerSet.mem_facesFinset.mpr (LowerSet.empty_mem_finset_iff_ne_bot.mpr hΔ)⟩
  obtain ⟨σ₀, hσ₀_mem, hσ₀_eq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  refine ⟨Δ.sum_hVector_eq_faceCount_self d, ?_⟩
  rw [LowerSet.faceCount_def]
  exact Finset.card_pos.mpr ⟨σ₀, LowerSet.mem_facesOfCard.mpr
    ⟨LowerSet.mem_facesFinset.mp hσ₀_mem, hσ₀_eq.symm⟩⟩

end KrullDimension

/-! ### Concrete `Fin 3` Examples over `ℚ` -/

section FinThreeWitnesses

attribute [local instance] MvPolynomial.gradedAlgebra

private def edgePlusVertexLowerSetFinThree : LowerSet (Finset (Fin 3)) :=
  PaperLib.AbstractSimplicialComplex.edgePlusVertexFinThree.faceIdeal.ofSetLowerSet

private lemma edgePlusVertexLowerSetFinThree_toSet :
    edgePlusVertexLowerSetFinThree.toSetLowerSet =
      PaperLib.AbstractSimplicialComplex.edgePlusVertexFinThree.faceIdeal :=
  LowerSet.toSetLowerSet_ofSetLowerSet _

private lemma mem_edgePlusVertexLowerSetFinThree_iff {σ : Finset (Fin 3)} :
    σ ∈ edgePlusVertexLowerSetFinThree ↔ σ = ∅ ∨ σ ⊆ {0, 1} ∨ σ = {2} := by
  rw [edgePlusVertexLowerSetFinThree, LowerSet.mem_ofSetLowerSet,
    AbstractSimplicialComplex.coe_mem_faceIdeal_iff,
    PaperLib.AbstractSimplicialComplex.mem_edgePlusVertexFinThree_iff]
  constructor
  · rintro (rfl | ⟨_, hs⟩)
    · exact Or.inl rfl
    · exact Or.inr hs
  · rintro (rfl | hs)
    · exact Or.inl rfl
    · refine σ.eq_empty_or_nonempty.imp id fun hne ↦ ⟨hne, hs⟩

private lemma edgePlusVertexLowerSetFinThree_card_le (σ : Finset (Fin 3))
    (hσ : σ ∈ edgePlusVertexLowerSetFinThree) : σ.card ≤ 2 := by
  rcases mem_edgePlusVertexLowerSetFinThree_iff.mp hσ with rfl | hsub | rfl
  · simp
  · exact (Finset.card_le_card hsub).trans (by decide)
  · simp

private lemma facesFinset_edgePlusVertexLowerSetFinThree :
    edgePlusVertexLowerSetFinThree.facesFinset =
      ({∅, {0}, {1}, {2}, {0, 1}} : Finset (Finset (Fin 3))) := by
  ext σ
  rw [LowerSet.mem_facesFinset, mem_edgePlusVertexLowerSetFinThree_iff]
  fin_cases σ <;> decide

private lemma faceCount_edgePlusVertexLowerSetFinThree (k : ℕ) :
    edgePlusVertexLowerSetFinThree.faceCount k =
      if k = 0 then 1 else if k = 1 then 3 else if k = 2 then 1 else 0 := by
  rw [LowerSet.faceCount_def, LowerSet.facesOfCard_def, facesFinset_edgePlusVertexLowerSetFinThree]
  rcases eq_or_ne k 0 with rfl | hk0
  · decide
  rcases eq_or_ne k 1 with rfl | hk1
  · decide
  rcases eq_or_ne k 2 with rfl | hk2
  · decide
  · simp only [hk0, hk1, hk2, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ hσ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

/-- For the non-Cohen–Macaulay complex `edgePlusVertexFinThree` (an edge `{0, 1}` plus an isolated
vertex `{2}`), `(1 - t)^2 * Hilb(ℚ[Δ], t) = 1 + t - t^2` (note the negative `h`-vector entry
`h₂ = -1`). -/
theorem hilbertSeries_edgePlusVertexFinThree_mul_sq :
    GradedAlgebra.hilbertSeries ℚ
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin 3) ℚ)
          (PaperLib.AbstractSimplicialComplex.edgePlusVertexFinThree.stanleyReisnerIdeal ℚ)) *
        (1 - PowerSeries.X) ^ 2 =
      1 + PowerSeries.X - PowerSeries.X ^ 2 := by
  have hideal : PaperLib.AbstractSimplicialComplex.edgePlusVertexFinThree.stanleyReisnerIdeal ℚ =
      stanleyReisnerIdeal ℚ edgePlusVertexLowerSetFinThree.toSetLowerSet := by
    rw [AbstractSimplicialComplex.stanleyReisnerIdeal_def, edgePlusVertexLowerSetFinThree_toSet]
  rw [hideal, hilbertSeries_stanleyReisnerRing_mul_one_sub_X_pow ℚ
    edgePlusVertexLowerSetFinThree edgePlusVertexLowerSetFinThree_card_le]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [faceCount_edgePlusVertexLowerSetFinThree]
  norm_num
  ring

/-- Krull dimension of `edgePlusVertexFinThree` over `ℚ` equals `2`. -/
theorem ringKrullDim_edgePlusVertexFinThree :
    ringKrullDim
        (PaperLib.AbstractSimplicialComplex.edgePlusVertexFinThree.StanleyReisnerRing ℚ) =
      2 := by
  have hne : edgePlusVertexLowerSetFinThree ≠ ⊥ :=
    LowerSet.empty_mem_finset_iff_ne_bot.mp
      (mem_edgePlusVertexLowerSetFinThree_iff.mpr (Or.inl rfl))
  have heq :
      stanleyReisnerIdeal ℚ PaperLib.AbstractSimplicialComplex.edgePlusVertexFinThree.faceIdeal =
        stanleyReisnerIdeal ℚ edgePlusVertexLowerSetFinThree.toSetLowerSet :=
    congrArg (stanleyReisnerIdeal ℚ) edgePlusVertexLowerSetFinThree_toSet.symm
  let e : PaperLib.AbstractSimplicialComplex.edgePlusVertexFinThree.StanleyReisnerRing ℚ ≃+*
      StanleyReisnerRing ℚ edgePlusVertexLowerSetFinThree.toSetLowerSet :=
    (Ideal.quotientEquivAlgOfEq ℚ heq).toRingEquiv
  rw [ringKrullDim_eq_of_ringEquiv e, ringKrullDim_stanleyReisnerRing_eq_sup_card ℚ hne,
    facesFinset_edgePlusVertexLowerSetFinThree]
  have hsup : ({∅, {0}, {1}, {2}, {0, 1}} : Finset (Finset (Fin 3))).sup Finset.card = 2 := by
    decide
  rw [hsup]
  rfl

/-- For the hollow triangle `∂Δ² = LowerSet.Iio Finset.univ` (`S¹`),
`(1 - t)^2 * Hilb(ℚ[∂Δ²], t) = 1 + t + t^2`. -/
theorem hilbertSeries_simplexBoundary_fin_three_mul_sq :
    GradedAlgebra.hilbertSeries ℚ
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin 3) ℚ)
          (stanleyReisnerIdeal ℚ (LowerSet.Iio (Finset.univ : Finset (Fin 3))).toSetLowerSet)) *
        (1 - PowerSeries.X) ^ 2 =
      1 + PowerSeries.X + PowerSeries.X ^ 2 := by
  have hcard : ∀ σ ∈ LowerSet.Iio (Finset.univ : Finset (Fin 3)), σ.card ≤ 2 := fun σ hσ ↦ by
    have hss := LowerSet.mem_Iio_iff.mp hσ
    have hlt : σ.card < (Finset.univ : Finset (Fin 3)).card := Finset.card_lt_card hss
    simp at hlt
    omega
  rw [hilbertSeries_stanleyReisnerRing_mul_one_sub_X_pow_eq_sum_hVector ℚ _ hcard,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 := LowerSet.hVector_Iio (by simp : (Finset.univ : Finset (Fin 3)).card = 2 + 1)
    (by decide : 0 ≤ 2)
  have h1 := LowerSet.hVector_Iio (by simp : (Finset.univ : Finset (Fin 3)).card = 2 + 1)
    (by decide : 1 ≤ 2)
  have h2 := LowerSet.hVector_Iio (by simp : (Finset.univ : Finset (Fin 3)).card = 2 + 1)
    (by decide : 2 ≤ 2)
  rw [h0, h1, h2]
  simp [add_assoc]

/-- Krull dimension of the hollow-triangle Stanley–Reisner ring over `ℚ` equals `2`. -/
theorem ringKrullDim_simplexBoundary_fin_three :
    ringKrullDim
        (StanleyReisnerRing ℚ (LowerSet.Iio (Finset.univ : Finset (Fin 3))).toSetLowerSet) =
      2 := by
  have hne : LowerSet.Iio (Finset.univ : Finset (Fin 3)) ≠ ⊥ :=
    LowerSet.empty_mem_finset_iff_ne_bot.mp (LowerSet.mem_Iio_iff.mpr (by decide))
  rw [ringKrullDim_stanleyReisnerRing_eq_sup_card ℚ hne]
  have hsup : (LowerSet.Iio (Finset.univ : Finset (Fin 3))).facesFinset.sup Finset.card = 2 := by
    have hset : (LowerSet.Iio (Finset.univ : Finset (Fin 3))).facesFinset =
        Finset.univ.filter (· ≠ (Finset.univ : Finset (Fin 3))) := by
      ext σ
      rw [LowerSet.mem_facesFinset, LowerSet.mem_Iio_iff, Finset.mem_filter]
      simp [lt_iff_le_and_ne]
    rw [hset]
    decide
  rw [hsup]
  rfl

/-- Concrete colon-ideal recurrence witness on `ℚ[X₀, X₁, X₂]`: decomposing the ideal
`I = (X₀ X₂)` against `u = X₁ X₂` exhibits
`Hilb(ℚ[X₀, X₁, X₂]/(X₀ X₂), t) = t² * Hilb(ℚ[X₀, X₁, X₂]/((X₀ X₂) : X₁ X₂), t) + Hilb(ℚ[Δ], t)`
where `Δ` is `edgePlusVertexFinThree`. -/
theorem colon_recurrence_edgePlusVertex_fin_three :
    let I : Ideal (MvPolynomial (Fin 3) ℚ) := Ideal.span {X 0 * X 2}
    let u : MvPolynomial (Fin 3) ℚ := X 1 * X 2
    GradedAlgebra.hilbertSeries ℚ
        (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin 3) ℚ) I) =
      PowerSeries.X ^ 2 *
          GradedAlgebra.hilbertSeries ℚ
            (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin 3) ℚ)
              (I.colon ({u} : Set (MvPolynomial (Fin 3) ℚ)))) +
        GradedAlgebra.hilbertSeries ℚ
          (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (Fin 3) ℚ)
            (PaperLib.AbstractSimplicialComplex.edgePlusVertexFinThree.stanleyReisnerIdeal
              ℚ)) := by
  intro I u
  have hI : I.IsHomogeneous (homogeneousSubmodule (Fin 3) ℚ) := by
    refine Ideal.homogeneous_span _ _ ?_
    rintro _ hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨2, (mem_homogeneousSubmodule 2 _).mpr
      ((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 2))⟩
  have hu : u.IsHomogeneous 2 := (isHomogeneous_X ℚ 1).mul (isHomogeneous_X ℚ 2)
  have hsup : I ⊔ Ideal.span {u} =
      PaperLib.AbstractSimplicialComplex.edgePlusVertexFinThree.stanleyReisnerIdeal ℚ := by
    rw [PaperLib.AbstractSimplicialComplex.stanleyReisnerIdeal_edgePlusVertexFinThree]
    change Ideal.span {X (0 : Fin 3) * X 2} ⊔ Ideal.span {X 1 * X 2} = _
    rw [← Ideal.span_union, Set.singleton_union, Set.insert_eq]
  have hrec := hilbertSeries_quotient_eq_X_pow_mul_colon_add_sup hI hu
  dsimp only [I, u] at hrec ⊢
  rwa [hsup] at hrec

end FinThreeWitnesses

end MvPolynomial

end
