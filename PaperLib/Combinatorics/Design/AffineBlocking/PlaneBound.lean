module

public import PaperLib.Combinatorics.Design.AffineBlocking.LineFree
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Combinatorics.Design.AffineBlocking.Jamison

/-!
# Planar Line-Free Sharpness and 3D Plane-Incidence Blocking Bounds

Planar sharpness of the coordinate-avoiding hypercube (`r_line(F^2) = (#F - 1)^2` and
`r_p((ZMod p)^2) = (p - 1)^2`), finite incidence counting for affine planes (`affinePlanesFinset`)
in `Fin 3 → F`, planar restriction of `2`-blocking sets via Jamison–Brouwer–Schrijver, the
quadratic plane-excess inequality and `2q^2 + (√2 - 1) q - 2` lower bound on
`affineBlockingNumber 2 3 F` for `3 ≤ #F` (Elsholtz–Führer–Füredi–Kovács–Pach–Simon–Velich),
and concrete `ZMod 3` witnesses.

## Main definitions

- `PaperLib.AffineBlocking.affinePlanesFinset`: finite set of all affine planes (codimension-`1`
  affine subspaces) in `Fin 3 → F`.

## Main results

- `PaperLib.AffineBlocking.maxLineFreeCard_two`,
  `PaperLib.AffineBlocking.maxAPFreeCard_prime_two`: exact `2`-dimensional line-free and
  `p`-AP-free cardinalities `(#F - 1)^2` and `(p - 1)^2`.
- `PaperLib.AffineBlocking.affineHyperplane_eq_iff`: scalar-proportionality characterization of
  equal affine hyperplanes.
- `PaperLib.AffineBlocking.affinePlanesFinset_def`,
  `PaperLib.AffineBlocking.mem_affinePlanesFinset_iff`,
  `PaperLib.AffineBlocking.card_affinePlanesFinset`,
  `PaperLib.AffineBlocking.card_filter_mem_point_affinePlanesFinset`,
  `PaperLib.AffineBlocking.card_filter_mem_pair_affinePlanesFinset`: affine planes in
  `Fin 3 → F`, total plane count `q * (q^2 + q + 1)`, point-incidence count `q^2 + q + 1`, and
  pair-incidence count `q + 1`.
- `PaperLib.AffineBlocking.sum_card_filter_mem_affinePlanesFinset`,
  `PaperLib.AffineBlocking.sum_card_filter_mem_mul_sub_one_affinePlanesFinset`: first and second
  factorial moment identities for point-plane incidences in `Fin 3 → F`.
- `PaperLib.AffineBlocking.card_inter_affinePlane_ge_of_isBlockingSet_two`,
  `PaperLib.AffineBlocking.isBlockingSet_two_three_quadratic`,
  `PaperLib.AffineBlocking.affineBlockingNumber_two_three_ge`,
  `PaperLib.AffineBlocking.maxLineFreeCard_three_le`,
  `PaperLib.AffineBlocking.maxAPFreeCard_prime_three_le`: planar restriction `2q - 1` lower
  bound, quadratic plane-excess inequality, and `2q^2 + (√2 - 1)q - 2` blocking lower bound in
  `3D`.
- `PaperLib.AffineBlocking.maxLineFreeCard_two_zmod_three`,
  `PaperLib.AffineBlocking.card_affinePlanesFinset_zmod_three`,
  `PaperLib.AffineBlocking.maxLineFreeCard_three_zmod_three_le`: concrete `ZMod 3` witnesses.

## References

- R. E. Jamison, *Covering finite fields with cosets of subspaces*, J. Combin. Theory Ser. A,
  1977, `doi:10.1016/0097-3165(77)90001-2`.
- A. E. Brouwer and A. Schrijver, *The blocking number of an affine space*, J. Combin. Theory
  Ser. A, 1978, `doi:10.1016/0097-3165(78)90013-4`.
- A. A. Bruen, *Polynomial multiplicities over finite fields and intersection sets*, J. Combin.
  Theory Ser. A, 1992, `doi:10.1016/0097-3165(92)90035-s`.
- T. Szőnyi, *Blocking sets in Desarguesian affine and projective planes*, Finite Fields Appl.,
  1997, `doi:10.1006/ffta.1996.0176`.
- J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, Oxford Univ. Press, 1998,
  `doi:10.1093/oso/9780198502951.001.0001`.
- P. Dembowski, *Finite Geometries*, Springer, 1968, `doi:10.1007/978-3-642-62012-6`.
* Benedek Kovács, *A superlinear improvement on line-free sets in $\mathbb{F}_p^3$*,
  arXiv:2605.23437 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Affine

namespace PaperLib.AffineBlocking

/-! ### 1. Planar line-free and progression-free sharpness -/

section PlanarLineFree

/-- Exact `2`-dimensional line-free cardinality: for every finite field `F`,
`maxLineFreeCard 2 F = (Fintype.card F - 1) ^ 2`. -/
theorem maxLineFreeCard_two (F : Type*) [Field F] [Fintype F] :
    maxLineFreeCard 2 F = (Fintype.card F - 1) ^ 2 := by
  have hsum := affineBlockingNumber_add_maxLineFreeCard (by decide : 1 ≤ 2) F
  rw [show (2 - 1 : ℕ) = 1 from rfl, affineBlockingNumber_one_two] at hsum
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_lt (Fintype.one_lt_card (α := F)))
  rw [hk] at hsum ⊢
  have hlhs : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hrhs : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
  have hsub : k + 1 - 1 = k := by omega
  rw [hlhs, hrhs] at hsum
  rw [hsub]
  omega

/-- Exact `2`-dimensional `p`-AP-free cardinality over a prime field `ZMod p`:
`maxAPFreeCard p 2 (ZMod p) = (p - 1) ^ 2`. -/
theorem maxAPFreeCard_prime_two (p : ℕ) [Fact p.Prime] :
    maxAPFreeCard p 2 (ZMod p) = (p - 1) ^ 2 := by
  rw [maxAPFreeCard_prime_eq_maxLineFreeCard, maxLineFreeCard_two, ZMod.card]

end PlanarLineFree

/-! ### 2. Affine planes in `Fin 3 → F` and incidence counts -/

section AffinePlanes

private lemma sum_mul_sub_smul_single {n : ℕ} {K : Type*} [CommRing K] (b : Fin n → K)
    (c₁ c₂ : K) (j k : Fin n) :
    (∑ i : Fin n, b i *
      (c₁ • Pi.single (M := fun _ ↦ K) j 1 - c₂ • Pi.single (M := fun _ ↦ K) k 1) i) =
      c₁ * b j - c₂ * b k := by
  classical
  have hsingle : ∀ m : Fin n,
      (∑ i : Fin n, b i * Pi.single (M := fun _ ↦ K) m (1 : K) i) = b m := fun m ↦ by
    rw [Finset.sum_eq_single m]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne (M := fun _ ↦ K) hi]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hdot : (∑ i : Fin n, b i *
      (c₁ • Pi.single (M := fun _ ↦ K) j 1 - c₂ • Pi.single (M := fun _ ↦ K) k 1) i) =
      c₁ * (∑ i : Fin n, b i * Pi.single (M := fun _ ↦ K) j 1 i) -
        c₂ * (∑ i : Fin n, b i * Pi.single (M := fun _ ↦ K) k 1 i) := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
      (Finset.sum_congr rfl fun i _ ↦ by ring)
  rw [hdot, hsingle j, hsingle k]

/-- Two affine hyperplanes in `Fin n → K` with nonzero normal vectors coincide if and only if
their defining linear equations are nonzero scalar multiples of each other. -/
theorem affineHyperplane_eq_iff {n : ℕ} {K : Type*} [Field K] {a a' : Fin n → K} (ha : a ≠ 0)
    (ha' : a' ≠ 0) (c c' : K) :
    affineHyperplane a c = affineHyperplane a' c' ↔
      ∃ μ : K, μ ≠ 0 ∧ a' = μ • a ∧ c' = μ * c := by
  constructor
  · intro hEq
    have hdir := congrArg AffineSubspace.direction hEq
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp ha
    let μ : K := a' i₀ / a i₀
    have ha'_eq : a' = μ • a := by
      ext j
      let v : Fin n → K :=
        a i₀ • Pi.single (M := fun _ ↦ K) j 1 - a j • Pi.single (M := fun _ ↦ K) i₀ 1
      have hv : v ∈ (affineHyperplane a c).direction := by
        rw [mem_direction_affineHyperplane_iff ha c, sum_mul_sub_smul_single, mul_comm, sub_self]
      have hv' : v ∈ (affineHyperplane a' c').direction := hdir ▸ hv
      rw [mem_direction_affineHyperplane_iff ha' c', sum_mul_sub_smul_single] at hv'
      have hprod : a i₀ * a' j = a j * a' i₀ := sub_eq_zero.mp hv'
      simp only [Pi.smul_apply, smul_eq_mul, μ]
      rw [div_mul_eq_mul_div, eq_div_iff hi₀, mul_comm (a' i₀) (a j), ← hprod, mul_comm]
    have hμ : μ ≠ 0 := fun h0 ↦ ha' (by rw [ha'_eq, h0, zero_smul])
    obtain ⟨p₀, hp₀⟩ := (isCodimAffineSubspace_one_affineHyperplane ha c).nonempty
    have hp₀' : p₀ ∈ affineHyperplane a' c' := hEq ▸ hp₀
    rw [SetLike.mem_coe] at hp₀
    rw [mem_affineHyperplane_iff] at hp₀ hp₀'
    refine ⟨μ, hμ, ha'_eq, ?_⟩
    calc c' = ∑ i : Fin n, a' i * p₀ i := hp₀'.symm
      _ = ∑ i : Fin n, μ * (a i * p₀ i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [ha'_eq, Pi.smul_apply, smul_eq_mul, mul_assoc]
      _ = μ * c := by rw [← Finset.mul_sum, hp₀]
  · rintro ⟨μ, hμ, rfl, rfl⟩
    apply SetLike.coe_injective; ext x
    simp only [SetLike.mem_coe, mem_affineHyperplane_iff]
    have hsum : (∑ i : Fin n, (μ • a) i * x i) = μ * ∑ i : Fin n, a i * x i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul, mul_assoc]
    rw [hsum]
    exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ hμ h⟩

/-- Finite set of all affine planes (codimension-`1` affine subspaces) in `Fin 3 → F`. -/
@[expose]
noncomputable def affinePlanesFinset (F : Type*) [Field F] [Fintype F] :
    Finset (AffineSubspace F (Fin 3 → F)) := by
  classical
  exact ((Finset.univ.erase (0 : Fin 3 → F)) ×ˢ (Finset.univ : Finset F)).image
    fun p ↦ affineHyperplane p.1 p.2

/-- Definitional unfolding of `PaperLib.AffineBlocking.affinePlanesFinset`. -/
theorem affinePlanesFinset_def (F : Type*) [Field F] [Fintype F] :
    affinePlanesFinset F =
      (by
        classical
        exact ((Finset.univ.erase (0 : Fin 3 → F)) ×ˢ (Finset.univ : Finset F)).image
          fun p ↦ affineHyperplane p.1 p.2) := by
  rfl

/-- Membership characterization for `PaperLib.AffineBlocking.affinePlanesFinset`. -/
@[simp, grind =]
theorem mem_affinePlanesFinset_iff {F : Type*} [Field F] [Fintype F]
    {P : AffineSubspace F (Fin 3 → F)} :
    P ∈ affinePlanesFinset F ↔ IsCodimAffineSubspace F 1 P := by
  classical
  rw [affinePlanesFinset_def, Finset.mem_image,
    isCodimAffineSubspace_one_iff_exists_affineHyperplane]
  constructor
  · rintro ⟨⟨a, c⟩, hac, rfl⟩
    rw [Finset.mem_product, Finset.mem_erase] at hac
    exact ⟨a, hac.1.1, c, rfl⟩
  · rintro ⟨a, ha, c, rfl⟩
    exact ⟨(a, c), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩,
      Finset.mem_univ c⟩, rfl⟩

private noncomputable def planeParamFinset (F : Type*) [Field F] [Fintype F] :
    Finset ((Fin 3 → F) × F) := by
  classical
  exact (Finset.univ.erase (0 : Fin 3 → F)) ×ˢ (Finset.univ : Finset F)

private lemma planeParamFinset_eq (F : Type*) [Field F] [Fintype F] [DecidableEq (Fin 3 → F)] :
    planeParamFinset F = (Finset.univ.erase (0 : Fin 3 → F)) ×ˢ (Finset.univ : Finset F) := by
  ext ⟨a, c⟩; simp [planeParamFinset]

private lemma card_planeParamFinset_fiber (F : Type*) [Field F] [Fintype F]
    {P : AffineSubspace F (Fin 3 → F)} (hP : P ∈ affinePlanesFinset F) :
    (@Finset.filter ((Fin 3 → F) × F) (fun p ↦ affineHyperplane p.1 p.2 = P)
      (Classical.decPred _) (planeParamFinset F)).card = Fintype.card F - 1 := by
  classical
  obtain ⟨a₀, ha₀, c₀, rfl⟩ :=
    isCodimAffineSubspace_one_iff_exists_affineHyperplane.mp (mem_affinePlanesFinset_iff.mp hP)
  let g : F → (Fin 3 → F) × F := fun μ ↦ (μ • a₀, μ * c₀)
  have hg_inj : Function.Injective g := fun μ₁ μ₂ hEq ↦ by
    have hsmul : μ₁ • a₀ = μ₂ • a₀ := congrArg Prod.fst hEq
    have hsub : (μ₁ - μ₂) • a₀ = 0 := by rw [sub_smul, hsmul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right ha₀)
  have hEq :
      (@Finset.filter ((Fin 3 → F) × F)
          (fun p ↦ affineHyperplane p.1 p.2 = affineHyperplane a₀ c₀)
          (Classical.decPred _) (planeParamFinset F)) =
        (Finset.univ.erase (0 : F)).image g := by
    ext ⟨a, c⟩
    simp only [Finset.mem_filter, planeParamFinset_eq, Finset.mem_product, Finset.mem_erase,
      Finset.mem_univ, and_true, Finset.mem_image, g]
    constructor
    · rintro ⟨ha, hplane⟩
      obtain ⟨μ, hμ, ha_eq, hc_eq⟩ := (affineHyperplane_eq_iff ha₀ ha c₀ c).mp hplane.symm
      exact ⟨μ, hμ, Prod.ext ha_eq.symm hc_eq.symm⟩
    · rintro ⟨μ, hμ, hpair⟩
      have ha_eq : a = μ • a₀ := (congrArg Prod.fst hpair).symm
      have hc_eq : c = μ * c₀ := (congrArg Prod.snd hpair).symm
      refine ⟨ha_eq ▸ smul_ne_zero hμ ha₀,
        (affineHyperplane_eq_iff (ha_eq ▸ smul_ne_zero hμ ha₀) ha₀ c c₀).mpr
          ⟨μ⁻¹, inv_ne_zero hμ, by rw [ha_eq, smul_smul, inv_mul_cancel₀ hμ, one_smul],
            by rw [hc_eq, ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]⟩⟩
  rw [hEq, Finset.card_image_of_injective _ hg_inj,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]

private lemma card_filter_planeParamFinset_eq {F : Type*} [Field F] [Fintype F]
    {T : Finset (AffineSubspace F (Fin 3 → F))} (hT : T ⊆ affinePlanesFinset F) :
    (@Finset.filter ((Fin 3 → F) × F) (fun p ↦ affineHyperplane p.1 p.2 ∈ T)
      (Classical.decPred _) (planeParamFinset F)).card = T.card * (Fintype.card F - 1) := by
  classical
  let s := @Finset.filter ((Fin 3 → F) × F) (fun p ↦ affineHyperplane p.1 p.2 ∈ T)
    (Classical.decPred _) (planeParamFinset F)
  have hmaps : ∀ p ∈ s, affineHyperplane p.1 p.2 ∈ T := fun p hp ↦ by
    simp only [s, Finset.mem_filter] at hp; exact hp.2
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ P ∈ T, (s.filter fun p ↦ affineHyperplane p.1 p.2 = P).card =
      Fintype.card F - 1 := fun P hPT ↦ by
    have hEq : (s.filter fun p ↦ affineHyperplane p.1 p.2 = P) =
        @Finset.filter ((Fin 3 → F) × F) (fun p ↦ affineHyperplane p.1 p.2 = P)
          (Classical.decPred _) (planeParamFinset F) := by
      ext p; simp only [s, Finset.mem_filter]
      exact ⟨fun ⟨⟨hp, _⟩, h⟩ ↦ ⟨hp, h⟩, fun ⟨hp, h⟩ ↦ ⟨⟨hp, h ▸ hPT⟩, h⟩⟩
    rw [hEq]; exact card_planeParamFinset_fiber F (hT hPT)
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]

private lemma sum_planeParamFinset_eq (F : Type*) [Field F] [Fintype F]
    (g : AffineSubspace F (Fin 3 → F) → ℝ) :
    ∑ p ∈ planeParamFinset F, g (affineHyperplane p.1 p.2) =
      ((Fintype.card F : ℝ) - 1) * ∑ P ∈ affinePlanesFinset F, g P := by
  classical
  have hmaps : ∀ p ∈ planeParamFinset F, affineHyperplane p.1 p.2 ∈ affinePlanesFinset F := by
    intro p hp
    rw [mem_affinePlanesFinset_iff]
    rw [planeParamFinset_eq, Finset.mem_product, Finset.mem_erase] at hp
    exact isCodimAffineSubspace_one_affineHyperplane hp.1.1 p.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps fun p ↦ g (affineHyperplane p.1 p.2)]
  have hcongr :
      (∑ P ∈ affinePlanesFinset F,
          ∑ p ∈ planeParamFinset F with affineHyperplane p.1 p.2 = P,
            g (affineHyperplane p.1 p.2)) =
        ∑ P ∈ affinePlanesFinset F, ((Fintype.card F : ℝ) - 1) * g P := by
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hinner :
        (∑ p ∈ planeParamFinset F with affineHyperplane p.1 p.2 = P,
            g (affineHyperplane p.1 p.2)) =
          ∑ _p ∈ @Finset.filter ((Fin 3 → F) × F) (fun p ↦ affineHyperplane p.1 p.2 = P)
            (Classical.decPred _) (planeParamFinset F), g P :=
      Finset.sum_congr (by ext p; simp) fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [hinner, Finset.sum_const, card_planeParamFinset_fiber F hP, nsmul_eq_mul,
      Nat.cast_sub (Nat.le_of_lt Fintype.one_lt_card), Nat.cast_one]
  rw [hcongr, Finset.mul_sum]

private lemma mul_sub_one_cancel_of_one_lt {q a b : ℕ} (hq : 1 < q)
    (h : a * (q - 1) = b * (q - 1)) : a = b :=
  Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hq) h

private lemma pow_three_sub_one_eq {q : ℕ} (hq : 1 ≤ q) :
    q ^ 3 - 1 = (q ^ 2 + q + 1) * (q - 1) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hq
  rw [hk]; zify [Nat.one_le_pow 3 (k + 1) (Nat.succ_pos k), Nat.le_add_left 1 k]; ring

/-- Total number of affine planes in `Fin 3 → F`:
`(affinePlanesFinset F).card = Fintype.card F * (Fintype.card F ^ 2 + Fintype.card F + 1)`. -/
theorem card_affinePlanesFinset (F : Type*) [Field F] [Fintype F] :
    (affinePlanesFinset F).card =
      Fintype.card F * (Fintype.card F ^ 2 + Fintype.card F + 1) := by
  classical
  have h1 := card_filter_planeParamFinset_eq (F := F) (Finset.Subset.refl (affinePlanesFinset F))
  have hfilt :
      (@Finset.filter ((Fin 3 → F) × F)
          (fun p ↦ affineHyperplane p.1 p.2 ∈ affinePlanesFinset F)
          (Classical.decPred _) (planeParamFinset F)) = planeParamFinset F := by
    ext p; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro hp
    rw [mem_affinePlanesFinset_iff]
    rw [planeParamFinset_eq, Finset.mem_product, Finset.mem_erase] at hp
    exact isCodimAffineSubspace_one_affineHyperplane hp.1.1 p.2
  rw [hfilt, planeParamFinset_eq, Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 3 → F)), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Finset.card_univ] at h1
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hpow : (Fintype.card F ^ 3 - 1) * Fintype.card F =
      (Fintype.card F * (Fintype.card F ^ 2 + Fintype.card F + 1)) * (Fintype.card F - 1) := by
    rw [pow_three_sub_one_eq (Nat.le_of_lt hq)]; ring
  rw [hpow] at h1
  exact mul_sub_one_cancel_of_one_lt hq h1.symm

/-- Number of affine planes in `Fin 3 → F` passing through a point `x`:
`((affinePlanesFinset F).filter fun P ↦ x ∈ P).card = Fintype.card F ^ 2 + Fintype.card F + 1`. -/
theorem card_filter_mem_point_affinePlanesFinset (F : Type*) [Field F] [Fintype F]
    (x : Fin 3 → F) :
    (@Finset.filter (AffineSubspace F (Fin 3 → F)) (fun P ↦ x ∈ P) (Classical.decPred _)
      (affinePlanesFinset F)).card = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  classical
  have h1 := card_filter_planeParamFinset_eq
    (@Finset.filter_subset _ (fun P ↦ x ∈ P) (Classical.decPred _) (affinePlanesFinset F))
  let ψ : (Fin 3 → F) → (Fin 3 → F) × F := fun a ↦ (a, ∑ i, a i * x i)
  have hfilt :
      (@Finset.filter ((Fin 3 → F) × F)
          (fun p ↦ affineHyperplane p.1 p.2 ∈
            @Finset.filter (AffineSubspace F (Fin 3 → F)) (fun P ↦ x ∈ P)
              (Classical.decPred _) (affinePlanesFinset F))
          (Classical.decPred _) (planeParamFinset F)) =
        (Finset.univ.erase (0 : Fin 3 → F)).image ψ := by
    ext ⟨a, c⟩
    simp only [Finset.mem_filter, planeParamFinset_eq, Finset.mem_product, Finset.mem_erase,
      Finset.mem_univ, and_true, mem_affinePlanesFinset_iff, Finset.mem_image, ψ]
    constructor
    · rintro ⟨ha, _, hx⟩; rw [mem_affineHyperplane_iff] at hx; exact ⟨a, ha, Prod.ext rfl hx⟩
    · rintro ⟨a', ha', hpair⟩
      have ha_eq : a = a' := (congrArg Prod.fst hpair).symm
      have hc_eq : c = ∑ i, a' i * x i := (congrArg Prod.snd hpair).symm
      refine ⟨ha_eq ▸ ha', isCodimAffineSubspace_one_affineHyperplane (ha_eq ▸ ha') c, ?_⟩
      rw [mem_affineHyperplane_iff, ha_eq, hc_eq]
  rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
    Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 3 → F)), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin] at h1
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  rw [pow_three_sub_one_eq (Nat.le_of_lt hq)] at h1
  exact mul_sub_one_cancel_of_one_lt hq h1.symm

/-- Number of affine planes in `Fin 3 → F` passing through two distinct points `u ≠ v`:
`((affinePlanesFinset F).filter fun P ↦ u ∈ P ∧ v ∈ P).card = Fintype.card F + 1`. -/
theorem card_filter_mem_pair_affinePlanesFinset (F : Type*) [Field F] [Fintype F]
    {u v : Fin 3 → F} (huv : u ≠ v) :
    (@Finset.filter (AffineSubspace F (Fin 3 → F)) (fun P ↦ u ∈ P ∧ v ∈ P)
      (fun _ ↦ @instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _))
      (affinePlanesFinset F)).card = Fintype.card F + 1 := by
  classical
  have h1 := card_filter_planeParamFinset_eq (Finset.filter_subset
    (fun P : AffineSubspace F (Fin 3 → F) ↦ u ∈ P ∧ v ∈ P) (affinePlanesFinset F))
  let w : Fin 3 → F := v - u
  have hw : w ≠ 0 := sub_ne_zero.mpr huv.symm
  let U : Submodule F (Fin 3 → F) := (affineHyperplane w 0).direction
  have hU_dim : Module.finrank F U = 2 := by
    have hc := (isCodimAffineSubspace_one_affineHyperplane hw 0).finrank_direction
    rwa [Module.finrank_fin_fun] at hc
  let eU : U ≃ₗ[F] (Fin 2 → F) :=
    LinearEquiv.ofFinrankEq U (Fin 2 → F) (by rw [hU_dim, Module.finrank_fin_fun])
  let A : Finset (Fin 3 → F) := (Finset.univ.filter (· ∈ U)).erase 0
  have hA_card : A.card = Fintype.card F ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, U.zero_mem⟩),
      ← Fintype.card_subtype, Fintype.card_congr eU.toEquiv, Fintype.card_fun, Fintype.card_fin]
  let ψ : (Fin 3 → F) → (Fin 3 → F) × F := fun a ↦ (a, ∑ i, a i * u i)
  have hdot_sub : ∀ b : Fin 3 → F,
      (∑ i : Fin 3, w i * b i) = (∑ i : Fin 3, b i * v i) - ∑ i : Fin 3, b i * u i := fun b ↦ by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [w, Pi.sub_apply]; ring
  have hfilt :
      (@Finset.filter ((Fin 3 → F) × F)
          (fun p ↦ affineHyperplane p.1 p.2 ∈
            @Finset.filter (AffineSubspace F (Fin 3 → F)) (fun P ↦ u ∈ P ∧ v ∈ P)
              (fun _ ↦ @instDecidableAnd _ _ (Classical.propDecidable _)
                (Classical.propDecidable _))
              (affinePlanesFinset F))
          (Classical.decPred _) (planeParamFinset F)) = A.image ψ := by
    ext ⟨a, c⟩
    simp only [Finset.mem_filter, planeParamFinset_eq, Finset.mem_product, Finset.mem_erase,
      Finset.mem_univ, and_true, true_and, mem_affinePlanesFinset_iff, Finset.mem_image, A, ψ]
    constructor
    · rintro ⟨ha, _, hu, hv⟩
      rw [mem_affineHyperplane_iff] at hu hv
      have haU : a ∈ U := by
        rw [mem_direction_affineHyperplane_iff hw 0, hdot_sub, hv, hu, sub_self]
      exact ⟨a, ⟨ha, haU⟩, Prod.ext rfl hu⟩
    · rintro ⟨a', ⟨ha', ha'U⟩, hpair⟩
      have ha_eq : a = a' := (congrArg Prod.fst hpair).symm
      have hc_eq : c = ∑ i, a' i * u i := (congrArg Prod.snd hpair).symm
      refine ⟨ha_eq ▸ ha', isCodimAffineSubspace_one_affineHyperplane (ha_eq ▸ ha') c, ?_, ?_⟩
      · rw [mem_affineHyperplane_iff, ha_eq, hc_eq]
      · rw [mem_affineHyperplane_iff, ha_eq, hc_eq]
        rw [mem_direction_affineHyperplane_iff hw 0, hdot_sub, sub_eq_zero] at ha'U
        exact ha'U
  rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), hA_card] at h1
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_lt hq)
  have hpow : Fintype.card F ^ 2 - 1 = (Fintype.card F + 1) * (Fintype.card F - 1) := by
    rw [hk]; zify [Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k), Nat.le_add_left 1 k]; ring
  rw [hpow] at h1
  exact mul_sub_one_cancel_of_one_lt hq h1.symm

end AffinePlanes

/-! ### 3. Incidence moment identities -/

section IncidenceMoments

/-- First moment of point-plane incidences in `Fin 3 → F`:
`∑ P ∈ affinePlanesFinset F, (B.filter (· ∈ P)).card = (q^2 + q + 1) * B.card`. -/
theorem sum_card_filter_mem_affinePlanesFinset (F : Type*) [Field F] [Fintype F]
    (B : Finset (Fin 3 → F)) :
    ∑ P ∈ affinePlanesFinset F, (@Finset.filter (Fin 3 → F) (· ∈ P) (Classical.decPred _) B).card =
      (Fintype.card F ^ 2 + Fintype.card F + 1) * B.card := by
  classical
  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  have hinner : ∀ x ∈ B, (∑ P ∈ affinePlanesFinset F, if x ∈ P then 1 else 0) =
      Fintype.card F ^ 2 + Fintype.card F + 1 := fun x _ ↦ by
    rw [← card_filter_mem_point_affinePlanesFinset F x, Finset.card_filter]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Second factorial moment of point-plane incidences in `Fin 3 → F`:
`∑ P ∈ affinePlanesFinset F, (B.filter (· ∈ P)).card * ((B.filter (· ∈ P)).card - 1) =
  (q + 1) * (B.card * (B.card - 1))`. -/
theorem sum_card_filter_mem_mul_sub_one_affinePlanesFinset (F : Type*) [Field F] [Fintype F]
    (B : Finset (Fin 3 → F)) :
    ∑ P ∈ affinePlanesFinset F,
        (@Finset.filter (Fin 3 → F) (· ∈ P) (Classical.decPred _) B).card *
          ((@Finset.filter (Fin 3 → F) (· ∈ P) (Classical.decPred _) B).card - 1) =
      (Fintype.card F + 1) * (B.card * (B.card - 1)) := by
  classical
  have hterm : ∀ P ∈ affinePlanesFinset F,
      (@Finset.filter (Fin 3 → F) (· ∈ P) (Classical.decPred _) B).card *
          ((@Finset.filter (Fin 3 → F) (· ∈ P) (Classical.decPred _) B).card - 1) =
        (B.offDiag.filter fun uv ↦ uv.1 ∈ P ∧ uv.2 ∈ P).card := fun P _ ↦ by
    have hfilt :
        (@Finset.filter (Fin 3 → F) (· ∈ P) (Classical.decPred _) B).offDiag =
          B.offDiag.filter fun uv ↦ uv.1 ∈ P ∧ uv.2 ∈ P := by
      ext ⟨u, v⟩; simp only [Finset.mem_offDiag, Finset.mem_filter]; tauto
    rw [← hfilt, Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
  have hinner : ∀ uv ∈ B.offDiag,
      (∑ P ∈ affinePlanesFinset F, if uv.1 ∈ P ∧ uv.2 ∈ P then 1 else 0) =
        Fintype.card F + 1 := fun uv huv ↦ by
    rw [← Finset.card_filter]
    exact card_filter_mem_pair_affinePlanesFinset F (Finset.mem_offDiag.mp huv).2.2
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, Finset.offDiag_card,
    Nat.mul_sub_left_distrib, mul_one, mul_comm]

end IncidenceMoments

/-! ### 4. Planar restriction and the 3D `2`-blocking lower bound -/

section ThreeDimPlaneBound

/-- Planar restriction of a `2`-blocking set: every affine plane `P` in `Fin 3 → F` meets a
`2`-blocking set `B` in at least `2 * Fintype.card F - 1` points. -/
theorem card_inter_affinePlane_ge_of_isBlockingSet_two {F : Type*} [Field F] [Fintype F]
    {B : Finset (Fin 3 → F)} (hB : IsBlockingSet F 2 (B : Set (Fin 3 → F)))
    {P : AffineSubspace F (Fin 3 → F)} (hP : P ∈ affinePlanesFinset F) :
    2 * Fintype.card F - 1 ≤
      (@Finset.filter (Fin 3 → F) (· ∈ P) (Classical.decPred _) B).card := by
  classical
  have hPcodim : IsCodimAffineSubspace F 1 P := mem_affinePlanesFinset_iff.mp hP
  obtain ⟨p₀, hp₀⟩ := hPcodim.nonempty
  have hdim : Module.finrank F P.direction = 2 := by
    have hc := hPcodim.finrank_direction; rwa [Module.finrank_fin_fun] at hc
  let e : (Fin 2 → F) ≃ₗ[F] P.direction :=
    LinearEquiv.ofFinrankEq (Fin 2 → F) P.direction (by rw [hdim, Module.finrank_fin_fun])
  let l : (Fin 2 → F) →ₗ[F] (Fin 3 → F) := P.direction.subtype.comp e.toLinearMap
  let f : (Fin 2 → F) →ᵃ[F] (Fin 3 → F) :=
    { toFun := fun y ↦ (e y : Fin 3 → F) +ᵥ p₀
      linear := l
      map_vadd' := fun p v ↦ by
        simp only [l, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
          Submodule.coe_subtype, map_add, Submodule.coe_add, vadd_eq_add]
        abel }
  have hf_inj : Function.Injective f :=
    fun _ _ h ↦ ((Submodule.subtype_injective _).comp e.injective) (add_right_cancel h)
  let BP : Finset (Fin 2 → F) := Finset.univ.filter fun y ↦ f y ∈ B
  have hBP_card : BP.card =
      (@Finset.filter (Fin 3 → F) (· ∈ P) (Classical.decPred _) B).card := by
    have himg : BP.image f = @Finset.filter (Fin 3 → F) (· ∈ P) (Classical.decPred _) B := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, BP]
      constructor
      · rintro ⟨y, hyB, rfl⟩
        exact ⟨hyB, AffineSubspace.vadd_mem_of_mem_direction (e y).property hp₀⟩
      · rintro ⟨hxB, hxP⟩
        have hdir : x -ᵥ p₀ ∈ P.direction := AffineSubspace.vsub_mem_direction hxP hp₀
        let y : Fin 2 → F := e.symm ⟨x -ᵥ p₀, hdir⟩
        have hfy : f y = x := by
          change (e y : Fin 3 → F) +ᵥ p₀ = x
          rw [show (e y : Fin 3 → F) = x -ᵥ p₀ from congrArg Subtype.val
            (e.apply_symm_apply ⟨x -ᵥ p₀, hdir⟩), vsub_vadd]
        exact ⟨y, hfy.symm ▸ hxB, hfy⟩
    rw [← himg, Finset.card_image_of_injective _ hf_inj]
  have hBP_block : IsBlockingSet F 1 (BP : Set (Fin 2 → F)) := by
    rw [isBlockingSet_iff]; intro L hL
    have hmap_codim : IsCodimAffineSubspace F 2 (L.map f) :=
      (isCodimAffineSubspace_sub_one_iff_isAffineLine (by decide : 1 ≤ 3)).mpr
        ((isCodimAffineSubspace_one_fin_two_iff_isAffineLine.mp hL).map_affineMap hf_inj)
    obtain ⟨x, hxB, hxmap⟩ := hB (L.map f) hmap_codim
    rw [← SetLike.mem_coe, AffineSubspace.coe_map] at hxmap
    obtain ⟨y, hyL, rfl⟩ := hxmap
    exact ⟨y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxB⟩), hyL⟩
  have hjam := card_le_of_isBlockingSet_one (by decide : 1 ≤ 2) hBP_block
  have hq : 1 ≤ Fintype.card F := Nat.le_of_lt Fintype.one_lt_card
  rw [hBP_card] at hjam; omega

private lemma sum_sq_le_sq_sum_of_nonneg {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∑ x ∈ s, f x ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 := Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have ih' := ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    nlinarith

private lemma natCast_mul_sub_one (m : ℕ) :
    ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  by_cases hm : 1 ≤ m
  · rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one]
  · have hm0 : m = 0 := by omega
    simp [hm0]

/-- Quadratic excess inequality for `2`-blocking sets in `Fin 3 → F`: for every finite field `F`,
if `B` is a `2`-blocking set with excess `t = |B| - (2q^2 - q)` over `q = #F`, then `0 ≤ t` and
`q * (2q - 1) * (q - 1)^2 ≤ q^2 * t^2 - (q^2 - 4q + 2) * t`. -/
theorem isBlockingSet_two_three_quadratic {F : Type*} [Field F] [Fintype F]
    {B : Finset (Fin 3 → F)} (hB : IsBlockingSet F 2 (B : Set (Fin 3 → F))) :
    let q : ℝ := Fintype.card F
    let t : ℝ := (B.card : ℝ) - (2 * q ^ 2 - q)
    0 ≤ t ∧ q * (2 * q - 1) * (q - 1) ^ 2 ≤ q ^ 2 * t ^ 2 - (q ^ 2 - 4 * q + 2) * t := by
  classical
  dsimp only
  set q : ℝ := (Fintype.card F : ℝ)
  set N : ℝ := (B.card : ℝ)
  set t : ℝ := N - (2 * q ^ 2 - q)
  have hq1 : 1 ≤ Fintype.card F := Nat.le_of_lt Fintype.one_lt_card
  have hqR : (1 : ℝ) < q := by simpa [q] using (Nat.cast_lt (α := ℝ)).mpr Fintype.one_lt_card
  let x : AffineSubspace F (Fin 3 → F) → ℝ :=
    fun P ↦ ((@Finset.filter (Fin 3 → F) (· ∈ P) (Classical.decPred _) B).card : ℝ)
  let y : AffineSubspace F (Fin 3 → F) → ℝ := fun P ↦ x P - (2 * q - 1)
  have hy_nonneg : ∀ P ∈ affinePlanesFinset F, 0 ≤ y P := fun P hP ↦ by
    have hcast : ((2 * Fintype.card F - 1 : ℕ) : ℝ) ≤ x P :=
      Nat.cast_le.mpr (card_inter_affinePlane_ge_of_isBlockingSet_two hB hP)
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * Fintype.card F), Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one] at hcast
    exact sub_nonneg.mpr hcast
  have hpar_sum : ∀ a : Fin 3 → F, a ≠ 0 → ∑ c : F, y (affineHyperplane a c) = t := by
    intro a _
    have hfiber : ∑ c : F, (B.filter (· ∈ affineHyperplane a c)).card = B.card := by
      have hcard := Finset.card_eq_sum_card_fiberwise
        (fun u (_ : u ∈ B) ↦ Finset.mem_univ (∑ i : Fin 3, a i * u i))
      have hcongr : (∑ c : F, (B.filter fun u ↦ (∑ i : Fin 3, a i * u i) = c).card) =
          ∑ c : F, (B.filter (· ∈ affineHyperplane a c)).card :=
        Finset.sum_congr rfl fun c _ ↦ congrArg Finset.card (by ext u; simp)
      rw [← hcongr, ← hcard]
    have hfiberR : (∑ c : F, x (affineHyperplane a c)) = N := by
      simpa [x, N] using congrArg (Nat.cast (R := ℝ)) hfiber
    calc ∑ c : F, y (affineHyperplane a c)
        = (∑ c : F, x (affineHyperplane a c)) - ∑ _c : F, (2 * q - 1) := by
          rw [Finset.sum_sub_distrib]
      _ = N - q * (2 * q - 1) := by rw [hfiberR, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = t := by simp only [t]; ring
  have ht_nonneg : 0 ≤ t := by
    let e₀ : Fin 3 → F := Pi.single (M := fun _ ↦ F) (0 : Fin 3) (1 : F)
    have he₀ : e₀ ≠ 0 := fun h0 ↦
      one_ne_zero (α := F) (by simpa [e₀] using congrFun h0 (0 : Fin 3))
    rw [← hpar_sum e₀ he₀]
    exact Finset.sum_nonneg fun c _ ↦ hy_nonneg _
      (mem_affinePlanesFinset_iff.mpr (isCodimAffineSubspace_one_affineHyperplane he₀ c))
  have hpar_sq : ∀ a ∈ Finset.univ.erase (0 : Fin 3 → F),
      ∑ c : F, y (affineHyperplane a c) ^ 2 ≤ t ^ 2 := fun a ha ↦ by
    have ha0 := Finset.ne_of_mem_erase ha
    have hnn : ∀ c ∈ (Finset.univ : Finset F), 0 ≤ y (affineHyperplane a c) := fun c _ ↦
      hy_nonneg _
        (mem_affinePlanesFinset_iff.mpr (isCodimAffineSubspace_one_affineHyperplane ha0 c))
    exact (sum_sq_le_sq_sum_of_nonneg hnn).trans_eq (by rw [hpar_sum a ha0])
  have hsum_upper : ∑ P ∈ affinePlanesFinset F, y P ^ 2 ≤ (q ^ 2 + q + 1) * t ^ 2 := by
    have hle : ((q - 1) * ∑ P ∈ affinePlanesFinset F, y P ^ 2) ≤ (q ^ 3 - 1) * t ^ 2 := by
      rw [← sum_planeParamFinset_eq F fun P ↦ y P ^ 2, planeParamFinset_eq, Finset.sum_product]
      calc ∑ a ∈ Finset.univ.erase (0 : Fin 3 → F), ∑ c : F, y (affineHyperplane a c) ^ 2
          ≤ ∑ _a ∈ Finset.univ.erase (0 : Fin 3 → F), t ^ 2 := Finset.sum_le_sum hpar_sq
        _ = (q ^ 3 - 1) * t ^ 2 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin 3 → F)),
            Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub (Nat.one_le_pow 3 _ hq1), Nat.cast_pow, Nat.cast_one]
    rw [show (q ^ 3 - 1) * t ^ 2 = (q - 1) * ((q ^ 2 + q + 1) * t ^ 2) by ring] at hle
    exact le_of_mul_le_mul_left hle (sub_pos.mpr hqR)
  have hsum1 : ∑ P ∈ affinePlanesFinset F, x P = (q ^ 2 + q + 1) * N := by
    simpa [x, q, N] using congrArg (Nat.cast (R := ℝ)) (sum_card_filter_mem_affinePlanesFinset F B)
  have hsum2 : ∑ P ∈ affinePlanesFinset F, x P * (x P - 1) = (q + 1) * (N * (N - 1)) := by
    have hcast := congrArg (Nat.cast (R := ℝ))
      (sum_card_filter_mem_mul_sub_one_affinePlanesFinset F B)
    rwa [Nat.cast_sum, Finset.sum_congr rfl fun P _ ↦ natCast_mul_sub_one _,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, natCast_mul_sub_one B.card] at hcast
  have hcardP : ((affinePlanesFinset F).card : ℝ) = q * (q ^ 2 + q + 1) := by
    simpa [q] using congrArg (Nat.cast (R := ℝ)) (card_affinePlanesFinset F)
  have hsum_y_sq : ∑ P ∈ affinePlanesFinset F, y P ^ 2 =
      (q + 1) * t ^ 2 + (q ^ 2 - 4 * q + 2) * t + q * (2 * q - 1) * (q - 1) ^ 2 := by
    have hy_exp : ∀ P ∈ affinePlanesFinset F,
        y P ^ 2 = x P * (x P - 1) - (4 * q - 3) * x P + (2 * q - 1) ^ 2 := fun P _ ↦ by
      simp only [y]; ring
    rw [Finset.sum_congr rfl hy_exp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcardP, hsum2, hsum1,
      show N = t + (2 * q ^ 2 - q) by simp only [t]; ring]
    ring
  rw [hsum_y_sq] at hsum_upper
  exact ⟨ht_nonneg, by linarith⟩

/-- **Elsholtz–Führer–Füredi–Kovács–Pach–Simon–Velich (2025) 3D lower bound.**
For every finite field `F` with `3 ≤ Fintype.card F`,
`2 * (#F)^2 + (√2 - 1) * #F - 2 ≤ a_2(3, F)`. -/
theorem affineBlockingNumber_two_three_ge (F : Type*) [Field F] [Fintype F]
    (hq : 3 ≤ Fintype.card F) :
    2 * (Fintype.card F : ℝ) ^ 2 + (Real.sqrt 2 - 1) * (Fintype.card F : ℝ) - 2 ≤
      (affineBlockingNumber 2 3 F : ℝ) := by
  obtain ⟨B, hB, hBcard⟩ := affineBlockingNumber_spec 2 3 F
  rw [← hBcard]
  obtain ⟨ht_nonneg, hquad⟩ := isBlockingSet_two_three_quadratic hB
  set q : ℝ := (Fintype.card F : ℝ)
  set t : ℝ := (B.card : ℝ) - (2 * q ^ 2 - q)
  set s : ℝ := Real.sqrt 2
  set t₀ : ℝ := s * q - 2
  have hq3 : (3 : ℝ) ≤ q := by simpa [q] using (Nat.cast_le (α := ℝ)).mpr hq
  have hs_gt : (7 / 5 : ℝ) < s := Real.lt_sqrt_of_sq_lt (by norm_num)
  have ht₀_pos : 0 < t₀ := by nlinarith
  have hP0_neg :
      q ^ 2 * t₀ ^ 2 - (q ^ 2 - 4 * q + 2) * t₀ - q * (2 * q - 1) * (q - 1) ^ 2 < 0 := by
    set r : ℝ := q - 3
    have hr : 0 ≤ r := sub_nonneg.mpr hq3
    have hq_eq : q = r + 3 := by simp only [r]; ring
    have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpoly :
        -(q ^ 2 * t₀ ^ 2 - (q ^ 2 - 4 * q + 2) * t₀ - q * (2 * q - 1) * (q - 1) ^ 2) =
          (5 * s - 5) * r ^ 3 + (41 * s - 47) * r ^ 2 + (113 * s - 140) * r +
            (105 * s - 136) := by
      simp only [t₀, hq_eq]; linear_combination (-(r + 3) ^ 4) * hs2
    have hpos : 0 < (5 * s - 5) * r ^ 3 + (41 * s - 47) * r ^ 2 + (113 * s - 140) * r +
        (105 * s - 136) := by
      have : 0 ≤ (5 * s - 5) * r ^ 3 := mul_nonneg (by linarith) (pow_nonneg hr 3)
      have : 0 ≤ (41 * s - 47) * r ^ 2 := mul_nonneg (by linarith) (sq_nonneg r)
      have : 0 ≤ (113 * s - 140) * r := mul_nonneg (by linarith) hr
      linarith
    linarith
  have ht_ge : t₀ ≤ t := by
    by_contra! hlt
    set a : ℝ := q ^ 2; set b : ℝ := q ^ 2 - 4 * q + 2; set c : ℝ := q * (2 * q - 1) * (q - 1) ^ 2
    have hc_pos : 0 < c :=
      mul_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos (by linarith))
    have hPt : 0 ≤ a * t ^ 2 - b * t - c := by simp only [a, b, c]; linarith
    have hid : t₀ * (a * t ^ 2 - b * t - c) - t * (a * t₀ ^ 2 - b * t₀ - c) =
        -(t₀ - t) * (a * t * t₀ + c) := by ring
    have hmul_pos : 0 < (t₀ - t) * (a * t * t₀ + c) := mul_pos (sub_pos.mpr hlt) (by positivity)
    nlinarith [hPt, hid]
  rw [show (B.card : ℝ) = t + (2 * q ^ 2 - q) by simp only [t]; ring]
  linarith

/-- Upper bound on the maximum line-free cardinality in `Fin 3 → F` for `3 ≤ #F`:
`maxLineFreeCard 3 F ≤ (#F)^3 - 2 * (#F)^2 - (√2 - 1) * #F + 2`. -/
theorem maxLineFreeCard_three_le (F : Type*) [Field F] [Fintype F] (hq : 3 ≤ Fintype.card F) :
    (maxLineFreeCard 3 F : ℝ) ≤
      (Fintype.card F : ℝ) ^ 3 - 2 * (Fintype.card F : ℝ) ^ 2 -
        (Real.sqrt 2 - 1) * (Fintype.card F : ℝ) + 2 := by
  have hsumR : (affineBlockingNumber 2 3 F : ℝ) + (maxLineFreeCard 3 F : ℝ) =
      (Fintype.card F : ℝ) ^ 3 := by
    exact_mod_cast affineBlockingNumber_add_maxLineFreeCard (by decide : 1 ≤ 3) F
  have hge := affineBlockingNumber_two_three_ge F hq
  linarith

/-- Upper bound on the maximum `p`-AP-free cardinality in `(ZMod p)^3` for primes `p ≥ 3`:
`maxAPFreeCard p 3 (ZMod p) ≤ p^3 - 2 * p^2 - (√2 - 1) * p + 2`. -/
theorem maxAPFreeCard_prime_three_le (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    (maxAPFreeCard p 3 (ZMod p) : ℝ) ≤
      (p : ℝ) ^ 3 - 2 * (p : ℝ) ^ 2 - (Real.sqrt 2 - 1) * (p : ℝ) + 2 := by
  rw [maxAPFreeCard_prime_eq_maxLineFreeCard]
  have hq : 3 ≤ Fintype.card (ZMod p) := by simpa [ZMod.card] using hp
  simpa [ZMod.card] using maxLineFreeCard_three_le (ZMod p) hq

end ThreeDimPlaneBound

/-! ### 5. Concrete `ZMod 3` witnesses -/

section ConcreteWitnesses

/-- Concrete planar cap-set witness: `maxLineFreeCard 2 (ZMod 3) = 4`. -/
theorem maxLineFreeCard_two_zmod_three : maxLineFreeCard 2 (ZMod 3) = 4 := by
  rw [maxLineFreeCard_two, ZMod.card]; norm_num

/-- Concrete 3D affine-plane count over `ZMod 3`: `(affinePlanesFinset (ZMod 3)).card = 39`. -/
theorem card_affinePlanesFinset_zmod_three : (affinePlanesFinset (ZMod 3)).card = 39 := by
  rw [card_affinePlanesFinset, ZMod.card]; norm_num

/-- Concrete 3D cap-set upper bound over `ZMod 3`: `maxLineFreeCard 3 (ZMod 3) ≤ 9`. -/
theorem maxLineFreeCard_three_zmod_three_le : maxLineFreeCard 3 (ZMod 3) ≤ 9 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hle := maxLineFreeCard_three_le (ZMod 3) (by rw [ZMod.card])
  rw [ZMod.card] at hle
  have hs : (7 / 5 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlt : (maxLineFreeCard 3 (ZMod 3) : ℝ) < 10 := by norm_num at hle; linarith
  have hltN : maxLineFreeCard 3 (ZMod 3) < 10 := by exact_mod_cast hlt
  omega

end ConcreteWitnesses

end PaperLib.AffineBlocking
