module

public import PaperLib.Probability.Ergodic.Riesz.UniversalCompleteness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Riesz Embedding into the Universal Completion $E^u$

This module constructs the canonical order-continuous Riesz embedding
`VectorLattice.univEmbed e : E →ₗ[ℝ] UniversalCompletion e ‹IsWeakOrderUnit e›.nonneg` of a
Dedekind complete real vector lattice `E` with weak order unit `e` into its universal completion
$E^u$, and proves its fundamental order-ideal, order-density, order-continuity, and
multiplicative intertwining properties:

1. **Archimedean orthogonal partition (`VectorLattice.archPart`)**: for every `x : E`, the
   fragments
   `archSeq e x n = compOf e (((n + 1 : ℕ) : ℝ) • e - |x|)⁺ - compOf e ((n : ℝ) • e - |x|)⁺`
   form a `CountableOrthPartition e` on each piece of which `x` is bounded.
2. **Canonical Riesz embedding (`VectorLattice.univEmbed`)**: `univEmbed e` is an injective
   order-continuous Riesz homomorphism mapping `e` to `1 : UniversalCompletion e he`, with
   order-dense order-ideal range `LinearMap.range (univEmbed e)`.
3. **Order-ideal identification and multiplication intertwining**:
   `principalOrderIdeal (1 : UniversalCompletion e he)` corresponds bijectively via `univEmbed e`
   to `principalOrderIdeal e` (`principalOrderIdeal_one_eq_range`), and `univEmbed e` intertwines
   `idealPosMul e` with multiplication in `UniversalCompletion e he` (`univEmbed_idealPosMul`).

## Main declarations

- `VectorLattice.archCum`, `VectorLattice.archSeq`, `VectorLattice.isFragment_archSeq`,
  `VectorLattice.archSeq_disjoint`, `VectorLattice.isLUB_archSeq`, `VectorLattice.archPart`
- `VectorLattice.univEmbed`, `VectorLattice.isLatticeHom_univEmbed`,
  `VectorLattice.univEmbed_unit`, `VectorLattice.univEmbed_injective`,
  `VectorLattice.principalOrderIdeal_one_eq_range`,
  `VectorLattice.isOrderIdeal_range_univEmbed`,
  `VectorLattice.isOrderDense_range_univEmbed`,
  `VectorLattice.isOrderContinuous_univEmbed`,
  `VectorLattice.univEmbed_idealPosMul`,
  `VectorLattice.univEmbed_real_surjective`

## References

* Youssef Azouzi, Marwa Masmoudi, *Some characterizations of ergodicity in Riesz spaces*,
  arXiv:2312.12454 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace VectorLattice

open PaperLib.VectorLattice

section UniversalEmbedSection

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

omit [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] in
private lemma disjoint_of_le_of_nonneg {a b a' b' : E} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haa : a ≤ a') (hbb : b ≤ b') (hd : Disjoint a' b') : Disjoint a b :=
  disjoint_of_abs_le_left (by rwa [abs_of_nonneg ha, abs_of_nonneg (ha.trans haa)])
    (disjoint_of_abs_le_right (by rwa [abs_of_nonneg hb, abs_of_nonneg (hb.trans hbb)]) hd)

omit [PosSMulMono ℝ E] [IsDedekindComplete E] in
private lemma principalBand_mono {a b : E} (ha : 0 ≤ a) (hab : a ≤ b) :
    principalBand a ≤ principalBand b :=
  (principalBand_le_iff (isBand_principalBand b)).mpr
    ((isBand_principalBand b).isOrderIdeal.mem_of_nonneg_of_le ha hab (mem_principalBand_self b))

omit [IsDedekindComplete E] in
private lemma disjoint_of_mem_principalBand {a b y : E} (hy : y ∈ principalBand a)
    (hab : Disjoint a b) : Disjoint y b :=
  ((principalBand_le_iff (isBand_disjointComplementSubmodule {b})).mpr
    fun _ hz ↦ Set.mem_singleton_iff.mp hz ▸ hab) hy b (Set.mem_singleton b)

omit [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] in
private lemma isFragment_inf_left {e u v : E} (he : 0 ≤ e)
    (hu : IsFragment u e) (hv : IsFragment v e) : IsFragment (u ⊓ v) u :=
  ((hu.inf_mem he hv).le_iff_isFragment_of_nonneg he hu).mp inf_le_left

omit [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] in
private lemma isFragment_inf_right {e u v : E} (he : 0 ≤ e)
    (hu : IsFragment u e) (hv : IsFragment v e) : IsFragment (u ⊓ v) v :=
  ((hu.inf_mem he hv).le_iff_isFragment_of_nonneg he hv).mp inf_le_right

private abbrev posMem {p a : E} (ha : a ∈ principalOrderIdeal p) :
    a⁺ ∈ principalOrderIdeal p :=
  (principalOrderIdeal p).posPart_mem ha

private abbrev negMem {p a : E} (ha : a ∈ principalOrderIdeal p) :
    a⁻ ∈ principalOrderIdeal p :=
  (principalOrderIdeal p).negPart_mem ha

/-- Cumulative Archimedean truncation `compOf e ((n : ℝ) • e - |x|)⁺`. -/
noncomputable def archCum (e x : E) (n : ℕ) : E :=
  compOf e ((n : ℝ) • e - |x|)⁺

/-- `n`-th layer `archCum e x (n + 1) - archCum e x n` of the Archimedean partition for `x`. -/
noncomputable def archSeq (e x : E) (n : ℕ) : E :=
  archCum e x (n + 1) - archCum e x n

private lemma archCum_zero (e x : E) : archCum e x 0 = 0 := by
  dsimp only [archCum]
  rw [Nat.cast_zero, zero_smul, zero_sub, posPart_eq_zero.mpr (neg_nonpos.mpr (abs_nonneg x)),
    compOf_zero]

private lemma archCum_mono {e : E} (he : 0 ≤ e) (x : E) {m n : ℕ} (hmn : m ≤ n) :
    archCum e x m ≤ archCum e x n :=
  compOf_mono he (posPart_nonneg _)
    (sup_le_sup_right
      (sub_le_sub_right (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr hmn) he) _) 0)

omit [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] in
private lemma isFragment_sub_of_le {e p q : E} (he : 0 ≤ e)
    (hp : IsFragment p e) (hq : IsFragment q e) (hpq : p ≤ q) : IsFragment (q - p) e := by
  have hp0 := (hp.nonneg_of_nonneg he).1
  have hqe := (hq.nonneg_of_nonneg he).2
  have hsub0 : 0 ≤ q - p := sub_nonneg.mpr hpq
  have hd1 : Disjoint (q - p) (e - q) :=
    disjoint_of_le_of_nonneg hsub0 (sub_nonneg.mpr hqe) (sub_le_self q hp0) le_rfl hq
  have hd2 : Disjoint (q - p) p :=
    disjoint_of_le_of_nonneg hsub0 hp0 (sub_le_sub_right hqe p) le_rfl hp.symm
  have heq : e - (q - p) = (e - q) + p := by abel
  change Disjoint (q - p) (e - (q - p))
  rw [heq]
  refine (disjoint_iff_of_nonneg hsub0 (add_nonneg (sub_nonneg.mpr hqe) hp0)).mpr ?_
  refine le_antisymm ?_ (le_inf hsub0 (add_nonneg (sub_nonneg.mpr hqe) hp0))
  rw [inf_comm]
  calc ((e - q) + p) ⊓ (q - p)
      ≤ ((e - q) ⊓ (q - p)) + (p ⊓ (q - p)) :=
          inf_add_le_add_inf (sub_nonneg.mpr hqe) hp0 hsub0
    _ = 0 := by
          rw [inf_comm (e - q) (q - p), (disjoint_iff_of_nonneg hsub0 (sub_nonneg.mpr hqe)).mp hd1,
            inf_comm p (q - p), (disjoint_iff_of_nonneg hsub0 hp0).mp hd2, add_zero]

/-- Each layer `archSeq e x n` is a fragment of `e` when `0 ≤ e`. -/
theorem isFragment_archSeq {e : E} (he : 0 ≤ e) (x : E) (n : ℕ) :
    IsFragment (archSeq e x n) e :=
  isFragment_sub_of_le he (isFragment_compOf e _) (isFragment_compOf e _)
    (archCum_mono he x (Nat.le_succ n))

/-- Distinct layers `archSeq e x m` and `archSeq e x n` (`m ≠ n`) are disjoint. -/
theorem archSeq_disjoint {e : E} (he : 0 ≤ e) (x : E) {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (archSeq e x m) (archSeq e x n) := by
  suffices hlt : ∀ {i j : ℕ}, i < j → Disjoint (archSeq e x i) (archSeq e x j) by
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hlt h
    · exact (hlt h).symm
  intro i j hij
  exact disjoint_of_le_of_nonneg ((isFragment_archSeq he x i).nonneg_of_nonneg he).1
    ((isFragment_archSeq he x j).nonneg_of_nonneg he).1
    ((sub_le_self _ ((isFragment_compOf e _).nonneg_of_nonneg he).1).trans (archCum_mono he x hij))
    (sub_le_sub_right ((isFragment_compOf e _).nonneg_of_nonneg he).2 _) (isFragment_compOf e _)

private lemma principalBandProj_eq_zero_of_disjoint_compOf {e y z : E} (he : IsWeakOrderUnit e)
    (hy : 0 ≤ y) (hdisj : Disjoint z (compOf e y)) : principalBandProj z y = 0 := by
  have h1 : e ⊓ y ≤ compOf e y := by
    simpa [one_nsmul] using (isLUB_inf_nsmul_compOf he.nonneg hy).1 ⟨1, rfl⟩
  have hdz_ey : Disjoint z (e ⊓ y) :=
    disjoint_of_abs_le_right (by
      rwa [abs_of_nonneg (le_inf he.nonneg hy), abs_of_nonneg (compOf_nonneg he.nonneg y)]) hdisj
  refine (bandProj_eq_zero_iff _).mpr fun v hv ↦ ?_
  have hdv_ey : Disjoint v (e ⊓ y) := disjoint_of_mem_principalBand hv hdz_ey
  have hvy_e : (|v| ⊓ y) ⊓ e = 0 := by
    calc (|v| ⊓ y) ⊓ e = |v| ⊓ (e ⊓ y) := by ac_rfl
      _ = 0 := (disjoint_iff_of_nonneg (abs_nonneg v) (le_inf he.nonneg hy)).mp
          ((disjoint_abs_left (x := v) (y := e ⊓ y)).mpr hdv_ey)
  have hvy0 : |v| ⊓ y = 0 := he.eq_zero_of_disjoint
    ((disjoint_iff_of_nonneg (le_inf (abs_nonneg v) hy) he.nonneg).mpr hvy_e)
  have hd_abs_vy : Disjoint |v| y := (disjoint_iff_of_nonneg (abs_nonneg v) hy).mpr hvy0
  exact ((disjoint_abs_left (x := v) (y := y)).mp hd_abs_vy).symm

private lemma isLUB_archCum {e : E} (he : IsWeakOrderUnit e) (x : E) :
    IsLUB (Set.range (archCum e x)) e := by
  let _ : IsArchimedeanLatticeGroup E :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
  refine ⟨by rintro _ ⟨n, rfl⟩; exact ((isFragment_compOf e _).nonneg_of_nonneg he.nonneg).2,
    fun w hw ↦ ?_⟩
  set z := e - (w ⊓ e)
  have hz0 : 0 ≤ z := sub_nonneg.mpr inf_le_right
  have hle_nsmul : ∀ n : ℕ, n • compOf e z ≤ |x| := fun n ↦ by
    have hdisj : Disjoint z (archCum e x n) :=
      disjoint_of_le_of_nonneg hz0 (compOf_nonneg he.nonneg _)
        (sub_le_sub_left (le_inf (hw ⟨n, rfl⟩)
          ((isFragment_compOf e _).nonneg_of_nonneg he.nonneg).2) e)
        le_rfl (isFragment_compOf e _).symm
    have hp0 := principalBandProj_eq_zero_of_disjoint_compOf he (posPart_nonneg _) hdisj
    rw [(isLatticeHom_principalBandProj z).map_posPart] at hp0
    have hle0 : principalBandProj z ((n : ℝ) • e - |x|) ≤ 0 :=
      (show principalBandProj z ((n : ℝ) • e - |x|) ≤
        (principalBandProj z ((n : ℝ) • e - |x|))⁺ from le_sup_left).trans_eq hp0
    rw [map_sub, map_smul, sub_nonpos] at hle0
    have hcomp_eq : principalBandProj z e = compOf e z := rfl
    rw [hcomp_eq, Nat.cast_smul_eq_nsmul ℝ n (compOf e z)] at hle0
    exact hle0.trans (bandProj_le _ _ (abs_nonneg x))
  have hcomp0 : compOf e z = 0 :=
    IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le
      (compOf_nonneg he.nonneg z) (abs_nonneg x) hle_nsmul
  have hz_eq : z = 0 :=
    he.eq_zero_of_disjoint (((bandProj_eq_zero_iff _).mp hcomp0) z (mem_principalBand_self z)).symm
  exact (sub_eq_zero.mp hz_eq).symm ▸ inf_le_left

/-- When `e` is a weak order unit, `e` is the least upper bound of `Set.range (archSeq e x)`. -/
theorem isLUB_archSeq {e : E} (he : IsWeakOrderUnit e) (x : E) :
    IsLUB (Set.range (archSeq e x)) e := by
  refine ⟨by
      rintro _ ⟨n, rfl⟩
      exact ((isFragment_archSeq he.nonneg x n).nonneg_of_nonneg he.nonneg).2,
    fun w hw ↦ (isLUB_archCum he x).2 ?_⟩
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero =>
    rw [archCum_zero e x]
    exact ((isFragment_archSeq he.nonneg x 0).nonneg_of_nonneg he.nonneg).1.trans (hw ⟨0, rfl⟩)
  | succ n ih =>
    have hdisj : Disjoint (archCum e x n) (archSeq e x n) :=
      disjoint_of_le_of_nonneg (compOf_nonneg he.nonneg _)
        ((isFragment_archSeq he.nonneg x n).nonneg_of_nonneg he.nonneg).1 le_rfl
        (sub_le_sub_right ((isFragment_compOf e _).nonneg_of_nonneg he.nonneg).2 _)
        (isFragment_compOf e _)
    calc archCum e x (n + 1)
        = archCum e x n + archSeq e x n := (add_sub_cancel _ _).symm
      _ = archCum e x n ⊔ archSeq e x n :=
          add_eq_sup_of_disjoint_of_nonneg (compOf_nonneg he.nonneg _)
            ((isFragment_archSeq he.nonneg x n).nonneg_of_nonneg he.nonneg).1 hdisj
      _ ≤ w := sup_le ih (hw ⟨n, rfl⟩)

/-- The countable orthogonal partition of `e` associated with `x : E`. -/
noncomputable def archPart {e : E} (he : IsWeakOrderUnit e) (x : E) :
    CountableOrthPartition e where
  seq := archSeq e x
  isFragment := isFragment_archSeq he.nonneg x
  pairwiseDisjoint _ _ hmn := archSeq_disjoint he.nonneg x hmn
  isLUB_range := isLUB_archSeq he x

private lemma principalBandProj_archSeq_mem_principalOrderIdeal {e : E} (he : 0 ≤ e) (x : E)
    (n : ℕ) : principalBandProj (archSeq e x n) x ∈ principalOrderIdeal (archSeq e x n) := by
  let _ : IsArchimedeanLatticeGroup E :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
  set y := (((n + 1 : ℕ) : ℝ) • e - |x|)⁺; set y' := (((n + 1 : ℕ) : ℝ) • e - |x|)⁻
  set c := archCum e x (n + 1)
  have hc_frag : IsFragment c e := isFragment_compOf e y
  have hproj_y' : principalBandProj c y' = 0 := by
    rw [principalBandProj_def, bandProj_eq_zero_iff]
    intro v hv
    have hsub1 : principalBand c ≤ principalBand y :=
      (principalBand_le_iff (isBand_principalBand y)).mpr (bandProj_mem (principalBand y) _ e)
    exact (disjoint_of_mem_principalBand (hsub1 hv) (disjoint_posPart_negPart _)).symm
  have hneg_pos : (-principalBandProj c (((n + 1 : ℕ) : ℝ) • e - |x|))⁺ = 0 := by
    rw [← map_neg, ← (isLatticeHom_principalBandProj c).map_posPart,
      posPart_def, ← negPart_def, hproj_y']
  have hle_c : principalBandProj c |x| ≤ ((n + 1 : ℕ) : ℝ) • c := by
    have h0 : 0 ≤ principalBandProj c (((n + 1 : ℕ) : ℝ) • e - |x|) :=
      neg_nonpos.mp ((show -principalBandProj c (((n + 1 : ℕ) : ℝ) • e - |x|) ≤
        (-principalBandProj c (((n + 1 : ℕ) : ℝ) • e - |x|))⁺ from le_sup_left).trans_eq hneg_pos)
    rw [map_sub, map_smul, principalBandProj_self_of_isFragment hc_frag, sub_nonneg] at h0; exact h0
  have hproj_c : principalBandProj (archSeq e x n) c = archSeq e x n := by
    have hdisj : Disjoint (archSeq e x n) (archCum e x n) :=
      disjoint_of_le_of_nonneg ((isFragment_archSeq he x n).nonneg_of_nonneg he).1
        (compOf_nonneg he _)
        (sub_le_sub_right ((isFragment_compOf e _).nonneg_of_nonneg he).2 _)
        le_rfl (isFragment_compOf e _).symm
    calc principalBandProj (archSeq e x n) c
        = principalBandProj (archSeq e x n) (archSeq e x n + archCum e x n) := by
          dsimp only [c, archSeq]; rw [sub_add_cancel]
      _ = principalBandProj (archSeq e x n) (archSeq e x n) +
            principalBandProj (archSeq e x n) (archCum e x n) := map_add _ _ _
      _ = archSeq e x n := by
          rw [principalBandProj_eq_self_of_mem_principalOrderIdeal
                ((isFragment_archSeq he x n).nonneg_of_nonneg he).1
                (mem_principalOrderIdeal_self _),
              principalBandProj_eq_zero_of_disjoint_of_mem_principalOrderIdeal hdisj
                (mem_principalOrderIdeal_self _), add_zero]
  have harch_le_c : archSeq e x n ≤ c :=
    sub_le_self c (compOf_nonneg he _)
  have hproj2 : principalBandProj (archSeq e x n) (principalBandProj c |x|) =
      principalBandProj (archSeq e x n) |x| := by
    rw [principalBandProj_principalBandProj he (isFragment_archSeq he x n) hc_frag,
      inf_of_le_left harch_le_c]
  refine (mem_principalOrderIdeal_iff_of_nonneg
    ((isFragment_archSeq he x n).nonneg_of_nonneg he).1).mpr ⟨(n + 1 : ℕ), Nat.cast_nonneg _, ?_⟩
  rw [principalBandProj_def, bandProj_abs, ← principalBandProj_def, ← hproj2]
  calc principalBandProj (archSeq e x n) (principalBandProj c |x|)
      ≤ principalBandProj (archSeq e x n) (((n + 1 : ℕ) : ℝ) • c) := bandProj_mono _ _ hle_c
    _ = ((n + 1 : ℕ) : ℝ) • archSeq e x n := by rw [map_smul, hproj_c]

private lemma archSeq_inf_proj_mem {e : E} (he : 0 ≤ e) (x y : E) (m n : ℕ) :
    principalBandProj (archSeq e x m ⊓ archSeq e y n) x ∈
      principalOrderIdeal (archSeq e x m ⊓ archSeq e y n) := by
  have hm_f := isFragment_archSeq he x m
  rw [← principalBandProj_inf_left he hm_f (isFragment_archSeq he y n)]
  exact principalBandProj_mem_principalOrderIdeal
    (isFragment_inf_left he hm_f (isFragment_archSeq he y n))
    (principalBandProj_archSeq_mem_principalOrderIdeal he x m)

/-- Canonical Riesz embedding `E →ₗ[ℝ] UniversalCompletion e ‹IsWeakOrderUnit e›.nonneg` sending
each `x : E` to its family of local principal band projections `(principalBandProj p x)`. -/
noncomputable def univEmbed (e : E) [IsWeakOrderUnit e] :
    E →ₗ[ℝ] UniversalCompletion e ‹IsWeakOrderUnit e›.nonneg where
  toFun x := UniversalCompletion.mk ⟨(archPart ‹IsWeakOrderUnit e› x).toOrthPartition,
    fun p ↦ principalBandProj p x,
    by rintro _ ⟨n, rfl⟩; dsimp only [archPart]
       exact principalBandProj_archSeq_mem_principalOrderIdeal ‹IsWeakOrderUnit e›.nonneg x n⟩
  map_add' x y := by
    let he := ‹IsWeakOrderUnit e›.nonneg
    let P := (archPart ‹IsWeakOrderUnit e› x).toOrthPartition.refine he
      (archPart ‹IsWeakOrderUnit e› y).toOrthPartition
    have hpx : ∀ p ∈ P.carrier, principalBandProj p x ∈ principalOrderIdeal p := by
      rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩; exact archSeq_inf_proj_mem he x y m n
    have hpy : ∀ p ∈ P.carrier, principalBandProj p y ∈ principalOrderIdeal p := by
      rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩; dsimp only [archPart]; rw [inf_comm]
      exact archSeq_inf_proj_mem he y x n m
    have hpxy : ∀ p ∈ P.carrier, principalBandProj p (x + y) ∈ principalOrderIdeal p :=
      fun p hp ↦ by rw [map_add]; exact (principalOrderIdeal p).add_mem (hpx p hp) (hpy p hp)
    have heq_of : ∀ (z : E) (hz : ∀ p ∈ P.carrier, principalBandProj p z ∈ principalOrderIdeal p),
        (UniversalCompletion.mk ⟨(archPart ‹IsWeakOrderUnit e› z).toOrthPartition,
          fun p ↦ principalBandProj p z,
          by rintro _ ⟨n, rfl⟩; dsimp only [archPart]
             exact principalBandProj_archSeq_mem_principalOrderIdeal he z n⟩ :
          UniversalCompletion e he) =
        UniversalCompletion.mk ⟨P, fun p ↦ principalBandProj p z, hz⟩ := fun z _ ↦
      UniversalCompletion.mk_sound (e := e) (he := he) (by
        rintro _ ⟨n, rfl⟩ q hq; dsimp only [archPart]
        rw [principalBandProj_principalBandProj he (P.isFragment q hq) (isFragment_archSeq he z n),
          principalBandProj_principalBandProj he (isFragment_archSeq he z n) (P.isFragment q hq),
          inf_comm])
    rw [heq_of (x + y) hpxy, heq_of x hpx, heq_of y hpy, UniversalCompletion.add_mk,
      UniversalCompletion.mk_eq_mk_iff]
    exact fun p _ ↦ map_add _ _ _
  map_smul' r x := by
    let he := ‹IsWeakOrderUnit e›.nonneg
    rw [RingHom.id_apply, UniversalCompletion.smul_mk]
    refine UniversalCompletion.mk_sound (e := e) (he := he) ?_
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩; dsimp only [archPart]
    rw [map_smul, map_smul, map_smul,
      principalBandProj_principalBandProj he (isFragment_archSeq he x n)
        (isFragment_archSeq he (r • x) m),
      principalBandProj_principalBandProj he (isFragment_archSeq he (r • x) m)
        (isFragment_archSeq he x n), inf_comm]

private lemma univEmbed_eq_mk_of_orthPartition (e : E) [IsWeakOrderUnit e] (x : E)
    (P : OrthPartition e)
    (hp : ∀ p ∈ P.carrier, principalBandProj p x ∈ principalOrderIdeal p) :
    univEmbed e x = UniversalCompletion.mk ⟨P, fun p ↦ principalBandProj p x, hp⟩ := by
  let he := ‹IsWeakOrderUnit e›.nonneg
  refine UniversalCompletion.mk_sound (e := e) (he := he) ?_
  rintro _ ⟨n, rfl⟩ q hq; dsimp only [archPart]
  rw [principalBandProj_principalBandProj he (P.isFragment q hq) (isFragment_archSeq he x n),
    principalBandProj_principalBandProj he (isFragment_archSeq he x n) (P.isFragment q hq),
    inf_comm]

/-- `univEmbed e` is a Riesz (vector lattice) homomorphism. -/
theorem isLatticeHom_univEmbed (e : E) [IsWeakOrderUnit e] :
    IsLatticeHom (univEmbed e) := by
  intro x y
  let he := ‹IsWeakOrderUnit e›.nonneg
  let P := (archPart ‹IsWeakOrderUnit e› x).toOrthPartition.refine he
    (archPart ‹IsWeakOrderUnit e› y).toOrthPartition
  have hpx : ∀ p ∈ P.carrier, principalBandProj p x ∈ principalOrderIdeal p := by
    rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩; exact archSeq_inf_proj_mem he x y m n
  have hpy : ∀ p ∈ P.carrier, principalBandProj p y ∈ principalOrderIdeal p := by
    rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩; dsimp only [archPart]; rw [inf_comm]
    exact archSeq_inf_proj_mem he y x n m
  have hpxy : ∀ p ∈ P.carrier, principalBandProj p (x ⊔ y) ∈ principalOrderIdeal p :=
    fun p hp ↦ by
      rw [(isLatticeHom_principalBandProj p).map_sup]
      exact (isOrderIdeal_principalOrderIdeal p).sup_mem (hpx p hp) (hpy p hp)
  rw [univEmbed_eq_mk_of_orthPartition e (x ⊔ y) P hpxy,
    univEmbed_eq_mk_of_orthPartition e x P hpx,
    univEmbed_eq_mk_of_orthPartition e y P hpy,
    UniversalCompletion.sup_mk, UniversalCompletion.mk_eq_mk_iff]
  exact fun p _ ↦ (isLatticeHom_principalBandProj p).map_sup x y

/-- `univEmbed e` maps the weak order unit `e` to `1 : UniversalCompletion e he`. -/
@[simp]
theorem univEmbed_unit (e : E) [IsWeakOrderUnit e] :
    univEmbed e e = 1 := by
  let he := ‹IsWeakOrderUnit e›.nonneg
  have htriv : ∀ p ∈ (OrthPartition.trivial e).carrier,
      principalBandProj p e ∈ principalOrderIdeal p := by
    intro p hp
    rw [Set.mem_singleton_iff.mp hp, principalBandProj_self_of_isFragment (isFragment_self e)]
    exact mem_principalOrderIdeal_self e
  rw [univEmbed_eq_mk_of_orthPartition e e (OrthPartition.trivial e) htriv,
    UniversalCompletion.one_eq_mk_on (OrthPartition.trivial e), UniversalCompletion.mk_eq_mk_iff]
  intro p hp
  rw [Set.mem_singleton_iff.mp hp, principalBandProj_self_of_isFragment (isFragment_self e)]

/-- `univEmbed e` is injective. -/
theorem univEmbed_injective (e : E) [IsWeakOrderUnit e] :
    Function.Injective (univEmbed e) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  dsimp only [univEmbed, LinearMap.coe_mk, AddHom.coe_mk] at hx
  rw [UniversalCompletion.zero_eq_mk_on (archPart ‹IsWeakOrderUnit e› x).toOrthPartition,
    UniversalCompletion.mk_eq_mk_iff] at hx
  exact eq_of_principalBandProj_partition_eq ‹IsWeakOrderUnit e› (archPart ‹IsWeakOrderUnit e› x)
    fun n ↦ (hx _ ⟨n, rfl⟩).trans (map_zero _).symm

/-- Every element of `principalOrderIdeal (1 : UniversalCompletion e he)` is the image
`univEmbed e y` of a unique `y ∈ principalOrderIdeal e`. -/
theorem principalOrderIdeal_one_eq_range (e : E) [IsWeakOrderUnit e]
    {u : UniversalCompletion e ‹IsWeakOrderUnit e›.nonneg}
    (hu : u ∈ principalOrderIdeal (1 : UniversalCompletion e ‹IsWeakOrderUnit e›.nonneg)) :
    ∃! y : E, y ∈ principalOrderIdeal e ∧ univEmbed e y = u := by
  let he := ‹IsWeakOrderUnit e›.nonneg
  obtain ⟨r, hr, hur⟩ :=
    (mem_principalOrderIdeal_iff_of_nonneg instIsWeakOrderUnitOneUniversalCompletion.nonneg).mp hu
  obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep u
  rw [← univEmbed_unit e, ← map_smul] at hur
  have hle_pos : UniversalCompletion.mk a ≤ univEmbed e (r • e) := (le_abs_self _).trans hur
  have hle_neg : univEmbed e (-r • e) ≤ UniversalCompletion.mk a := by
    have h1 : -(UniversalCompletion.mk a : UniversalCompletion e he) ≤ univEmbed e (r • e) :=
      (neg_le_abs _).trans hur
    have h2 : -univEmbed e (r • e) ≤ UniversalCompletion.mk a := neg_le.mp h1
    rwa [← map_neg, ← neg_smul] at h2
  have hpe_pos : ∀ p ∈ a.part.carrier,
      principalBandProj p (r • e) ∈ principalOrderIdeal p := fun p hp ↦ by
    rw [map_smul, principalBandProj_self_of_isFragment (a.part.isFragment p hp)]
    exact (principalOrderIdeal p).smul_mem r (mem_principalOrderIdeal_self p)
  have hpe_neg : ∀ p ∈ a.part.carrier,
      principalBandProj p (-r • e) ∈ principalOrderIdeal p := fun p hp ↦ by
    rw [map_smul, principalBandProj_self_of_isFragment (a.part.isFragment p hp)]
    exact (principalOrderIdeal p).smul_mem (-r) (mem_principalOrderIdeal_self p)
  rw [univEmbed_eq_mk_of_orthPartition e (r • e) a.part hpe_pos,
    UniversalCompletion.le_mk_iff] at hle_pos
  rw [univEmbed_eq_mk_of_orthPartition e (-r • e) a.part hpe_neg,
    UniversalCompletion.le_mk_iff] at hle_neg
  let sec (p : a.part.carrier) : E := a.val p.val + r • p.val
  have hsec0 : ∀ p : a.part.carrier, 0 ≤ sec p := fun p ↦ by
    have h1 := hle_neg p.val p.property
    rw [map_smul, principalBandProj_self_of_isFragment
        (a.part.isFragment p.val p.property), neg_smul] at h1
    have h2 := add_le_add_left h1 (r • p.val)
    simpa [sec, neg_add_cancel] using h2
  have hsec_mem : ∀ p : a.part.carrier, sec p ∈ principalBand p.val := fun p ↦
    (principalBand p.val).add_mem (mem_principalBand_of_mem_principalOrderIdeal
        (a.mem p.val p.property))
      ((principalBand p.val).smul_mem r (mem_principalBand_self p.val))
  have hsec_ub : ∀ y ∈ Set.range sec, y ≤ (2 * r) • e := by
    rintro _ ⟨p, rfl⟩
    have h1 := hle_pos p.val p.property
    rw [map_smul, principalBandProj_self_of_isFragment (a.part.isFragment p.val p.property)] at h1
    calc a.val p.val + r • p.val ≤ r • p.val + r • p.val := add_le_add_left h1 _
      _ = (2 * r) • p.val := by rw [← add_smul]; ring_nf
      _ ≤ (2 * r) • e := smul_le_smul_of_nonneg_left (a.part.le_unit he p.property) (by positivity)
  obtain ⟨z, hz_lub, hz_proj⟩ := exists_glue_of_orthPartition he a.part sec hsec0 hsec_mem
    ⟨(2 * r) • e, hsec_ub⟩
  obtain ⟨p₀, hp₀⟩ := a.part.nonempty
  have hz0 : 0 ≤ z := (hsec0 ⟨p₀, hp₀⟩).trans (hz_lub.1 ⟨⟨p₀, hp₀⟩, rfl⟩)
  set y := z - r • e
  have h2r : (0 : ℝ) ≤ 2 * r := by positivity
  have hyI : y ∈ principalOrderIdeal e :=
    (principalOrderIdeal e).sub_mem
      ((mem_principalOrderIdeal_iff_of_nonneg he).mpr
        ⟨2 * r, h2r, by rw [abs_of_nonneg hz0]; exact hz_lub.2 hsec_ub⟩)
      ((principalOrderIdeal e).smul_mem r (mem_principalOrderIdeal_self e))
  have hpy : ∀ p ∈ a.part.carrier,
      principalBandProj p y ∈ principalOrderIdeal p := fun p hp ↦ by
    have h1 := hz_proj ⟨p, hp⟩; dsimp only [sec] at h1
    rw [map_sub, h1, map_smul, principalBandProj_self_of_isFragment (a.part.isFragment p hp),
      add_sub_cancel_right]
    exact a.mem p hp
  have hy_eq : univEmbed e y = UniversalCompletion.mk a := by
    rw [univEmbed_eq_mk_of_orthPartition e y a.part hpy, UniversalCompletion.mk_eq_mk_iff]
    intro p hp; have h1 := hz_proj ⟨p, hp⟩; dsimp only [sec] at h1
    rw [map_sub, h1, map_smul, principalBandProj_self_of_isFragment (a.part.isFragment p hp),
      add_sub_cancel_right]
  exact ⟨y, ⟨hyI, hy_eq⟩, fun y' ⟨_, hy'⟩ ↦ univEmbed_injective e (hy'.trans hy_eq.symm)⟩

/-- The range `LinearMap.range (univEmbed e)` is an order ideal in `UniversalCompletion e he`. -/
theorem isOrderIdeal_range_univEmbed (e : E) [IsWeakOrderUnit e] :
    IsOrderIdeal (LinearMap.range (univEmbed e)) := by
  let he := ‹IsWeakOrderUnit e›.nonneg
  refine isOrderIdeal_iff.mpr fun {u v} huv ⟨x, hx⟩ ↦ ?_
  subst hx
  have habs_le : |u| ≤ univEmbed e |x| := huv.trans_eq ((isLatticeHom_univEmbed e).map_abs x).symm
  obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep u
  let P := a.part.refine he (archPart ‹IsWeakOrderUnit e› |x|).toOrthPartition
  have hpx : ∀ p ∈ P.carrier, principalBandProj p |x| ∈ principalOrderIdeal p := by
    rintro _ ⟨q, hq, _, ⟨n, rfl⟩, rfl⟩; dsimp only [archPart]
    have hn_f := isFragment_archSeq he |x| n
    rw [← principalBandProj_inf_right he (a.part.isFragment q hq) hn_f]
    exact principalBandProj_mem_principalOrderIdeal
      (isFragment_inf_right he (a.part.isFragment q hq) hn_f)
      (principalBandProj_archSeq_mem_principalOrderIdeal he |x| n)
  let a' : PreUniversalElem e he :=
    ⟨P, fun r ↦ by
      classical
      exact if h : ∃ p ∈ a.part.carrier,
          ∃ q ∈ (archPart ‹IsWeakOrderUnit e› |x|).toOrthPartition.carrier,
          r = p ⊓ q then
        principalBandProj r (a.val h.choose)
      else 0, by
      rintro _ ⟨p, hp, q, hq, rfl⟩
      have hex : ∃ p' ∈ a.part.carrier,
          ∃ q' ∈ (archPart ‹IsWeakOrderUnit e› |x|).toOrthPartition.carrier, p ⊓ q = p' ⊓ q' :=
        ⟨p, hp, q, hq, rfl⟩
      dsimp only; split_ifs
      rcases eq_or_ne hex.choose p with hpp | hpp
      · rw [hpp]
        exact principalBandProj_mem_principalOrderIdeal
          (isFragment_inf_left he (a.part.isFragment p hp)
            ((archPart ‹IsWeakOrderUnit e› |x|).toOrthPartition.isFragment q hq)) (a.mem p hp)
      · have hpq0 := le_inf (a.part.nonneg he hp)
          ((archPart ‹IsWeakOrderUnit e› |x|).toOrthPartition.nonneg he hq)
        have hle_hex : p ⊓ q ≤ hex.choose :=
          Eq.subst (motive := fun z ↦ z ≤ hex.choose) hex.choose_spec.2.choose_spec.2.symm
            (inf_le_left : hex.choose ⊓ hex.choose_spec.2.choose ≤ hex.choose)
        have hd_inf := (disjoint_iff_of_nonneg hpq0 hpq0).mp
          (disjoint_of_le_of_nonneg hpq0 hpq0 inf_le_left hle_hex
            (a.part.pairwiseDisjoint hp hex.choose_spec.1 (Ne.symm hpp)))
        rw [inf_idem] at hd_inf
        have h0_proj : principalBandProj (p ⊓ q) (a.val hex.choose) = 0 :=
          (congrArg (fun z ↦ principalBandProj z (a.val hex.choose)) hd_inf).trans
            (principalBandProj_zero_left _)
        rw [h0_proj]; exact (principalOrderIdeal (p ⊓ q)).zero_mem⟩
  have ha_eq : (UniversalCompletion.mk a : UniversalCompletion e he) =
      UniversalCompletion.mk a' := by
    refine UniversalCompletion.mk_sound (e := e) (he := he) ?_
    rintro p hp _ ⟨p', hp', q', hq', rfl⟩
    dsimp only [a']
    have hex : ∃ p'' ∈ a.part.carrier,
        ∃ q'' ∈ (archPart ‹IsWeakOrderUnit e› |x|).toOrthPartition.carrier,
        p' ⊓ q' = p'' ⊓ q'' :=
      ⟨p', hp', q', hq', rfl⟩
    split_ifs
    have hval_eq : principalBandProj (p' ⊓ q') (a.val hex.choose) =
        principalBandProj (p' ⊓ q') (a.val p') := by
      rcases eq_or_ne hex.choose p' with hpp | hpp
      · rw [hpp]
      · have hpq0 := le_inf (a.part.nonneg he hp')
          ((archPart ‹IsWeakOrderUnit e› |x|).toOrthPartition.nonneg he hq')
        have hle_hex : p' ⊓ q' ≤ hex.choose :=
          Eq.subst (motive := fun z ↦ z ≤ hex.choose) hex.choose_spec.2.choose_spec.2.symm
            (inf_le_left : hex.choose ⊓ hex.choose_spec.2.choose ≤ hex.choose)
        have hd_inf := (disjoint_iff_of_nonneg hpq0 hpq0).mp
          (disjoint_of_le_of_nonneg hpq0 hpq0 inf_le_left hle_hex
            (a.part.pairwiseDisjoint hp' hex.choose_spec.1 (Ne.symm hpp)))
        rw [inf_idem] at hd_inf
        have h0_l : principalBandProj (p' ⊓ q') (a.val hex.choose) = 0 :=
          (congrArg (fun z ↦ principalBandProj z (a.val hex.choose)) hd_inf).trans
            (principalBandProj_zero_left _)
        have h0_r : principalBandProj (p' ⊓ q') (a.val p') = 0 :=
          (congrArg (fun z ↦ principalBandProj z (a.val p')) hd_inf).trans
            (principalBandProj_zero_left _)
        rw [h0_l, h0_r]
    rw [hval_eq, ← principalBandProj_eq_self_of_mem_principalOrderIdeal
        (a.part.nonneg he hp) (a.mem p hp),
      principalBandProj_principalBandProj he
        ((a.part.isFragment p' hp').inf_mem he
          ((archPart ‹IsWeakOrderUnit e› |x|).toOrthPartition.isFragment q' hq'))
        (a.part.isFragment p hp)]
    rcases eq_or_ne p p' with rfl | hne
    · have hmem_p : principalBandProj (p ⊓ q') (a.val p) ∈ principalOrderIdeal p := by
        have hpq0 := le_inf (a.part.nonneg he hp)
          ((archPart ‹IsWeakOrderUnit e› |x|).toOrthPartition.nonneg he hq')
        obtain ⟨r, hr, hle⟩ := (mem_principalOrderIdeal_iff_of_nonneg hpq0).mp
          (principalBandProj_mem_principalOrderIdeal
            (isFragment_inf_left he (a.part.isFragment p hp)
              ((archPart ‹IsWeakOrderUnit e› |x|).toOrthPartition.isFragment q' hq'))
            (a.mem p hp))
        exact (mem_principalOrderIdeal_iff_of_nonneg (a.part.nonneg he hp)).mpr
          ⟨r, hr, hle.trans (smul_le_smul_of_nonneg_left inf_le_left hr)⟩
      rw [inf_of_le_left inf_le_left,
        principalBandProj_eq_self_of_mem_principalOrderIdeal (a.part.nonneg he hp) hmem_p]
    · have hd := disjoint_of_le_of_nonneg (a.part.nonneg he hp)
        (le_inf (a.part.nonneg he hp')
          ((archPart ‹IsWeakOrderUnit e› |x|).toOrthPartition.nonneg he hq')) le_rfl inf_le_left
        (a.part.pairwiseDisjoint hp hp' hne)
      rw [(disjoint_iff_of_nonneg (le_inf (a.part.nonneg he hp')
          ((archPart ‹IsWeakOrderUnit e› |x|).toOrthPartition.nonneg he hq'))
          (a.part.nonneg he hp)).mp hd.symm, principalBandProj_zero_left,
        principalBandProj_eq_zero_of_disjoint_of_mem_principalOrderIdeal hd
          (principalBandProj_mem_principalOrderIdeal
            (isFragment_inf_left he (a.part.isFragment p' hp')
              ((archPart ‹IsWeakOrderUnit e› |x|).toOrthPartition.isFragment q' hq'))
            (a.mem p' hp'))]
  rw [ha_eq] at habs_le ⊢
  change (UniversalCompletion.mk ⟨P, a'.val, a'.mem⟩ : UniversalCompletion e he) ⊔
    -(UniversalCompletion.mk ⟨P, a'.val, a'.mem⟩ : UniversalCompletion e he) ≤ univEmbed e |x|
    at habs_le
  rw [UniversalCompletion.neg_mk, UniversalCompletion.sup_mk,
    univEmbed_eq_mk_of_orthPartition e |x| P hpx, UniversalCompletion.le_mk_iff] at habs_le
  have hsec_pos_bdd : BddAbove (Set.range fun p : P.carrier ↦ (a'.val p.val)⁺) := ⟨|x|, by
    rintro _ ⟨p, rfl⟩
    have hsup_le : a'.val p.val ⊔ -a'.val p.val ≤ principalBandProj p.val |x| :=
        habs_le p.val p.property
    calc (a'.val p.val)⁺ ≤ a'.val p.val ⊔ -a'.val p.val := sup_le le_sup_left (abs_nonneg _)
      _ ≤ principalBandProj p.val |x| := hsup_le
      _ ≤ |x| := bandProj_le _ _ (abs_nonneg x)⟩
  have hsec_neg_bdd : BddAbove (Set.range fun p : P.carrier ↦ (a'.val p.val)⁻) := ⟨|x|, by
    rintro _ ⟨p, rfl⟩
    have hsup_le : a'.val p.val ⊔ -a'.val p.val ≤ principalBandProj p.val |x| :=
        habs_le p.val p.property
    calc (a'.val p.val)⁻ ≤ a'.val p.val ⊔ -a'.val p.val := sup_le le_sup_right (abs_nonneg _)
      _ ≤ principalBandProj p.val |x| := hsup_le
      _ ≤ |x| := bandProj_le _ _ (abs_nonneg x)⟩
  obtain ⟨y₁, _, hy₁⟩ := exists_glue_of_orthPartition he P (fun p ↦ (a'.val p.val)⁺)
    (fun _ ↦ posPart_nonneg _)
    (fun p ↦ mem_principalBand_of_mem_principalOrderIdeal (posMem
        (a'.mem p.val p.property))) hsec_pos_bdd
  obtain ⟨y₂, _, hy₂⟩ := exists_glue_of_orthPartition he P (fun p ↦ (a'.val p.val)⁻)
    (fun _ ↦ negPart_nonneg _)
    (fun p ↦ mem_principalBand_of_mem_principalOrderIdeal (negMem
        (a'.mem p.val p.property))) hsec_neg_bdd
  refine ⟨y₁ - y₂, ?_⟩
  have hpy : ∀ p ∈ P.carrier, principalBandProj p (y₁ - y₂) ∈ principalOrderIdeal p :=
    fun p hp ↦ by
      rw [map_sub, hy₁ ⟨p, hp⟩, hy₂ ⟨p, hp⟩, posPart_sub_negPart]; exact a'.mem p hp
  rw [univEmbed_eq_mk_of_orthPartition e (y₁ - y₂) P hpy, UniversalCompletion.mk_eq_mk_iff]
  exact fun p hp ↦ by rw [map_sub, hy₁ ⟨p, hp⟩, hy₂ ⟨p, hp⟩, posPart_sub_negPart]

/-- The range `LinearMap.range (univEmbed e)` is order-dense in `UniversalCompletion e he`. -/
theorem isOrderDense_range_univEmbed (e : E) [IsWeakOrderUnit e] :
    IsOrderDense (LinearMap.range (univEmbed e)) := by
  let he := ‹IsWeakOrderUnit e›.nonneg
  rw [isOrderDense_iff]
  intro u hu
  obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep u
  have hex_pos : ∃ p ∈ a.part.carrier, a.val p ≠ 0 := by
    by_contra! hall0
    apply hu.ne'
    rw [UniversalCompletion.zero_eq_mk_on a.part]
    exact UniversalCompletion.mk_sound (e := e) (he := he) fun p hp _ _ ↦ by
      rw [hall0 p hp, map_zero, map_zero]
  obtain ⟨p, hp, hval_ne⟩ := hex_pos
  have h0a : (0 : UniversalCompletion e he) ≤ UniversalCompletion.mk a := hu.le
  rw [UniversalCompletion.zero_eq_mk_on a.part, UniversalCompletion.le_mk_iff] at h0a
  have hval_pos : 0 < a.val p := lt_of_le_of_ne (h0a p hp) (Ne.symm hval_ne)
  have hpy : ∀ q ∈ a.part.carrier,
      principalBandProj q (a.val p) ∈ principalOrderIdeal q := fun q hq ↦ by
    rcases eq_or_ne q p with rfl | hqp
    · rw [principalBandProj_eq_self_of_mem_principalOrderIdeal (a.part.nonneg he hq) (a.mem q hq)]
      exact a.mem q hq
    · rw [principalBandProj_eq_zero_of_disjoint_of_mem_principalOrderIdeal
        (a.part.pairwiseDisjoint hq hp hqp) (a.mem p hp)]
      exact (principalOrderIdeal q).zero_mem
  refine ⟨univEmbed e (a.val p), ⟨a.val p, rfl⟩, ?_, ?_⟩
  · refine lt_of_le_of_ne ((isLatticeHom_univEmbed e).nonneg_of_nonneg hval_pos.le)
      fun h0 ↦ hval_ne ?_
    exact univEmbed_injective e (h0.symm.trans (map_zero (univEmbed e)).symm)
  · rw [univEmbed_eq_mk_of_orthPartition e (a.val p) a.part hpy, UniversalCompletion.le_mk_iff]
    intro q hq
    rcases eq_or_ne q p with rfl | hqp
    · rw [principalBandProj_eq_self_of_mem_principalOrderIdeal (a.part.nonneg he hq) (a.mem q hq)]
    · rw [principalBandProj_eq_zero_of_disjoint_of_mem_principalOrderIdeal
        (a.part.pairwiseDisjoint hq hp hqp) (a.mem p hp)]
      exact h0a q hq

/-- `univEmbed e` is order continuous. -/
theorem isOrderContinuous_univEmbed (e : E) [IsWeakOrderUnit e] :
    IsOrderContinuous (univEmbed e) := by
  rw [isOrderContinuous_iff]
  intro Γ _ _ _ x a hx
  obtain ⟨S, ⟨s₀, hs₀⟩, hdir, hglb, hbound⟩ := orderTendsto_iff.mp hx
  refine orderTendsto_iff.mpr ⟨univEmbed e '' S, ⟨univEmbed e s₀, s₀, hs₀, rfl⟩,
    hdir.mono_comp fun _ _ h ↦ (isLatticeHom_univEmbed e).monotone h,
    ⟨by rintro _ ⟨s, hs, rfl⟩
        exact (isLatticeHom_univEmbed e).nonneg_of_nonneg (hglb.1 hs),
     fun w hw ↦ ?_⟩,
    by rintro _ ⟨s, hs, rfl⟩; obtain ⟨α₀, hα₀⟩ := hbound s hs
       exact ⟨α₀, fun α hα ↦ by
         dsimp only [Function.comp_apply]; rw [← map_sub, ← (isLatticeHom_univEmbed e).map_abs]
         exact (isLatticeHom_univEmbed e).monotone (hα₀ α hα)⟩⟩
  have hsup0 : w ⊔ 0 = 0 := by
    refine le_antisymm ?_ le_sup_right
    by_contra hnot_le
    have hpos : (0 : UniversalCompletion e ‹IsWeakOrderUnit e›.nonneg) < w ⊔ 0 :=
      lt_of_le_of_ne le_sup_right fun h0 ↦ hnot_le (h0 ▸ le_rfl)
    obtain ⟨u, ⟨y, rfl⟩, hu_pos, hu_le⟩ :=
      (isOrderDense_iff.mp (isOrderDense_range_univEmbed e)) (x := w ⊔ 0) hpos
    have hy0 : 0 ≤ y := by
      have hneg0 : univEmbed e (y⁻) = 0 := by
        rw [(isLatticeHom_univEmbed e).map_negPart, negPart_eq_zero.mpr hu_pos.le]
      exact negPart_eq_zero.mp (univEmbed_injective e (hneg0.trans (map_zero _).symm))
    have hy_pos : 0 < y :=
      lt_of_le_of_ne hy0 fun h0 ↦ hu_pos.ne' (h0 ▸ map_zero (univEmbed e))
    have hy_lb : y ∈ lowerBounds S := fun s hs ↦ by
      have hle_u : univEmbed e y ≤ univEmbed e s := hu_le.trans
        (sup_le (hw ⟨s, hs, rfl⟩) ((isLatticeHom_univEmbed e).nonneg_of_nonneg (hglb.1 hs)))
      exact inf_eq_left.mp (univEmbed_injective e
        (by rw [(isLatticeHom_univEmbed e).map_inf, inf_eq_left.mpr hle_u]))
    exact not_le_of_gt hy_pos (hglb.2 hy_lb)
  exact le_sup_left.trans_eq hsup0

/-- On the positive cone of `principalOrderIdeal e`, `univEmbed e` intertwines `idealPosMul e` with
multiplication in `UniversalCompletion e he`. -/
theorem univEmbed_idealPosMul (e : E) [IsWeakOrderUnit e] {x y : E}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxI : x ∈ principalOrderIdeal e)
    (hyI : y ∈ principalOrderIdeal e) :
    univEmbed e (idealPosMul e x y) =
      (univEmbed e x : UniversalCompletion e ‹IsWeakOrderUnit e›.nonneg) *
        (univEmbed e y : UniversalCompletion e ‹IsWeakOrderUnit e›.nonneg) := by
  let he := ‹IsWeakOrderUnit e›.nonneg
  have htriv : ∀ z : E, z ∈ principalOrderIdeal e →
      ∀ p ∈ (OrthPartition.trivial e).carrier,
        principalBandProj p z ∈ principalOrderIdeal p := by
    intro z hz p hp
    rw [Set.mem_singleton_iff.mp hp, principalBandProj_eq_self_of_mem_principalOrderIdeal he hz]
    exact hz
  rw [univEmbed_eq_mk_of_orthPartition e (idealPosMul e x y) (OrthPartition.trivial e)
      (htriv _ (idealPosMul_mem_principalOrderIdeal he hxI hy hyI)),
    univEmbed_eq_mk_of_orthPartition e x (OrthPartition.trivial e) (htriv x hxI),
    univEmbed_eq_mk_of_orthPartition e y (OrthPartition.trivial e) (htriv y hyI),
    UniversalCompletion.mul_mk, UniversalCompletion.mk_eq_mk_iff]
  rintro _ hp
  rw [Set.mem_singleton_iff.mp hp,
    principalBandProj_eq_self_of_mem_principalOrderIdeal he
      (idealPosMul_mem_principalOrderIdeal he hxI hy hyI),
    principalBandProj_eq_self_of_mem_principalOrderIdeal he hxI,
    principalBandProj_eq_self_of_mem_principalOrderIdeal he hyI,
    idealMul_eq_idealPosMul_of_nonneg he hx hy hxI hyI]

/-- Non-vacuity witness: for `E = ℝ` and `e = 1`, `univEmbed (1 : ℝ)` is surjective onto
`UniversalCompletion (1 : ℝ) zero_le_one`. -/
theorem univEmbed_real_surjective :
    Function.Surjective (univEmbed (1 : ℝ)) := by
  intro u
  obtain ⟨a, rfl⟩ := UniversalCompletion.exists_rep u
  have h1 : ∃ p₀ ∈ a.part.carrier, p₀ = 1 := by
    by_contra! hne1
    have h0 : ∀ p ∈ a.part.carrier, p = 0 := fun p hp ↦ by
      have hf := a.part.isFragment p hp
      have hmin : min |p| |1 - p| = 0 := (disjoint_iff p (1 - p)).mp hf
      rw [abs_of_nonneg (hf.nonneg_of_nonneg zero_le_one).1,
        abs_of_nonneg (sub_nonneg.mpr (hf.nonneg_of_nonneg zero_le_one).2)] at hmin
      rcases min_choice p (1 - p) with hm | hm
      · exact hm ▸ hmin
      · exfalso; apply hne1 p hp; linarith [hm ▸ hmin]
    have hlub : (1 : ℝ) ≤ 0 := a.part.isLUB_carrier.2 fun p hp ↦ (h0 p hp).le
    linarith
  obtain ⟨p₀, hp₀, rfl⟩ := h1
  refine ⟨a.val 1, ?_⟩
  have h1_mem : a.val 1 ∈ principalOrderIdeal (1 : ℝ) := a.mem 1 hp₀
  have htriv : ∀ q ∈ (OrthPartition.trivial (1 : ℝ)).carrier,
      principalBandProj q (a.val 1) ∈ principalOrderIdeal q := fun q hq ↦ by
    rw [Set.mem_singleton_iff.mp hq,
      principalBandProj_eq_self_of_mem_principalOrderIdeal zero_le_one h1_mem]
    exact h1_mem
  rw [univEmbed_eq_mk_of_orthPartition (1 : ℝ) (a.val 1) (OrthPartition.trivial (1 : ℝ)) htriv]
  refine UniversalCompletion.mk_sound fun _ hq r hr ↦ ?_
  dsimp only
  rw [Set.mem_singleton_iff.mp hq,
    principalBandProj_eq_self_of_mem_principalOrderIdeal zero_le_one h1_mem]
  by_cases hr1 : r = 1
  · subst hr1; rw [principalBandProj_eq_self_of_mem_principalOrderIdeal zero_le_one h1_mem]
  · rw [principalBandProj_eq_zero_of_disjoint_of_mem_principalOrderIdeal
      (a.part.pairwiseDisjoint hr hp₀ hr1) h1_mem,
      principalBandProj_eq_zero_of_disjoint_of_mem_principalOrderIdeal
      (a.part.pairwiseDisjoint hp₀ hr (Ne.symm hr1)) (a.mem r hr)]

end UniversalEmbedSection

end VectorLattice
