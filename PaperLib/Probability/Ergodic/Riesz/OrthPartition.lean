module

public import PaperLib.Probability.Ergodic.Riesz.CondExp

import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Band Projection Calculus and Orthogonal Partitions

Foundational lattice-theoretic tools for universal completions of Dedekind complete real vector
lattices:

1. **Principal band projection calculus**: composition of principal band projections onto fragments
   (`principalBandProj_principalBandProj`), interaction with order ideals and `compOf`, and
   `isLatticeHom_principalBandProj`.
2. **Orthogonal partitions of unity (`VectorLattice.CountableOrthPartition`,
   `VectorLattice.OrthPartition`)**: trivial partitions, common refinements, orthogonal recovery
   (`eq_of_orthPartition_proj_eq`, `eq_of_principalBandProj_partition_eq`), and orthogonal gluing
   (`exists_glue_of_orthPartition`, `exists_glue_of_partition`).

## Main declarations

- `VectorLattice.principalBandProj_zero_left`,
  `VectorLattice.isLatticeHom_principalBandProj`,
  `VectorLattice.principalBandProj_principalBandProj`,
  `VectorLattice.mem_principalBand_of_mem_principalOrderIdeal`,
  `VectorLattice.principalBandProj_eq_zero_of_disjoint_of_mem_principalOrderIdeal`,
  `VectorLattice.principalBandProj_mem_principalOrderIdeal`,
  `VectorLattice.principalBandProj_self_of_isFragment`,
  `VectorLattice.principalBandProj_compOf_of_mem_principalOrderIdeal`,
  `VectorLattice.principalBandProj_compOf_eq_compOf`
- `VectorLattice.CountableOrthPartition`, `VectorLattice.CountableOrthPartition.trivial`,
  `VectorLattice.CountableOrthPartition.refine`,
  `VectorLattice.CountableOrthPartition.toOrthPartition`
- `VectorLattice.OrthPartition`, `VectorLattice.OrthPartition.trivial`,
  `VectorLattice.OrthPartition.refine`
- `VectorLattice.principalBandProj_eq_of_orthPartition_eq`,
  `VectorLattice.eq_of_orthPartition_proj_eq`,
  `VectorLattice.eq_of_principalBandProj_partition_eq`,
  `VectorLattice.isLUB_principalBandProj_of_nonneg`,
  `VectorLattice.exists_glue_of_orthPartition`, `VectorLattice.exists_glue_of_partition`

## References

* Youssef Azouzi, Marwa Masmoudi, *Some characterizations of ergodicity in Riesz spaces*,
  arXiv:2312.12454 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace VectorLattice

open PaperLib.VectorLattice

/-! ### Section 1: Band Projection Calculus -/

section BandProjLemmas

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

/-- The principal band projection onto `0` is identically `0`. -/
@[simp]
theorem principalBandProj_zero_left (x : E) : principalBandProj (0 : E) x = 0 := by
  rw [principalBandProj_def, bandProj_eq_zero_iff]
  intro y hy
  have hy0 : y ∈ (⊥ : Submodule ℝ E) := principalBand_zero (E := E) ▸ hy
  rw [(Submodule.mem_bot ℝ).mp hy0]
  exact disjoint_zero_right x

/-- Principal band projection is a vector lattice (Riesz) homomorphism. -/
theorem isLatticeHom_principalBandProj (p : E) : IsLatticeHom (principalBandProj p) := by
  intro x y
  rw [sup_eq_add_posPart_sub, sup_eq_add_posPart_sub, map_add, principalBandProj_def,
    bandProj_posPart, map_sub]

private lemma principalBandProj_mono_left {u v y : E} (hu : 0 ≤ u) (huv : u ≤ v) (hy : 0 ≤ y) :
    principalBandProj u y ≤ principalBandProj v y := by
  calc principalBandProj u y
      = principalBandProj v (principalBandProj u y) :=
        ((bandProj_eq_self_iff
          (IsDedekindComplete.hasProjectionProperty ‹IsDedekindComplete E› _
            (isBand_principalBand v))).mpr
          (principalBand_mono hu huv (bandProj_mem (principalBand u) _ y))).symm
    _ ≤ principalBandProj v y := bandProj_mono (principalBand v) _ (bandProj_le _ _ hy)

private lemma principalBandProj_add_disjoint_pair {p q : E} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : Disjoint p q) (y : E) :
    principalBandProj (p + q) y = principalBandProj p y + principalBandProj q y := by
  let _ : IsArchimedeanLatticeGroup E :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
  have hmem : principalBandProj p y + principalBandProj q y ∈ principalBand (p + q) :=
    (principalBand (p + q)).add_mem
      (principalBand_mono hp (le_add_of_nonneg_right hq) (bandProj_mem _ _ y))
      (principalBand_mono hq (le_add_of_nonneg_left hp) (bandProj_mem _ _ y))
  have hdisj_one : ∀ {a b : E}, Disjoint a b →
      Disjoint (y - (principalBandProj a y + principalBandProj b y)) a := fun {a b} hab ↦ by
    rw [show y - (principalBandProj a y + principalBandProj b y) =
        (y - principalBandProj a y) + -principalBandProj b y by abel]
    exact disjoint_add_left
      (sub_bandProj_mem_disjointComplement (principalBand a) _ y a (mem_principalBand_self a))
      (disjoint_neg_left.mpr (disjoint_of_mem_principalBand (bandProj_mem _ _ y) hab.symm))
  have hdisj : y - (principalBandProj p y + principalBandProj q y) ∈
      disjointComplement (principalBand (p + q) : Set E) := by
    intro v hv
    rw [principalBand_eq_doubleDisjointComplement] at hv
    refine (hv _ fun z hz ↦ ?_).symm
    rw [Set.mem_singleton_iff.mp hz]
    exact disjoint_add_right (hdisj_one hpq)
      (add_comm (principalBandProj p y) _ ▸ hdisj_one hpq.symm)
  exact bandProj_eq_of_decomp _ hmem hdisj (add_sub_cancel _ y).symm

/-- Composition of principal band projections onto fragments `p, q` of `e ≥ 0` equals
`principalBandProj (p ⊓ q)`. -/
theorem principalBandProj_principalBandProj {e p q : E} (he : 0 ≤ e)
    (hp : IsFragment p e) (hq : IsFragment q e) (x : E) :
    principalBandProj p (principalBandProj q x) = principalBandProj (p ⊓ q) x := by
  let _ : IsArchimedeanLatticeGroup E :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
  have hnonneg : ∀ w : E, 0 ≤ w →
      principalBandProj (p ⊓ q) w = principalBandProj p (principalBandProj q w) := fun w hw ↦ by
    have hpq0 : 0 ≤ p ⊓ q := ((hp.inf_mem he hq).nonneg_of_nonneg he).1
    have h1 : principalBandProj (p ⊓ q) w ≤ principalBandProj p (principalBandProj q w) := by
      rw [principalBandProj_def,
        ← (bandProj_eq_self_iff
          (IsDedekindComplete.hasProjectionProperty ‹IsDedekindComplete E› _
            (isBand_principalBand p))).mpr
          (principalBand_mono hpq0 inf_le_left (bandProj_mem _ _ w))]
      exact bandProj_mono _ _ (principalBandProj_mono_left hpq0 inf_le_right hw)
    set u := principalBandProj p (principalBandProj q w)
    have hu0 : 0 ≤ u := bandProj_nonneg _ _ (bandProj_nonneg _ _ hw)
    have hu_le_q : u ≤ principalBandProj q w := bandProj_le _ _ (bandProj_nonneg _ _ hw)
    have hu_mem_q : u ∈ principalBand q :=
      (isBand_principalBand q).isOrderIdeal.mem_of_nonneg_of_le hu0 hu_le_q (bandProj_mem _ _ w)
    have hsub_compl : p - (p ⊓ q) ≤ e - q := by
      rw [show p - (p ⊓ q) = (p - q)⁺ by rw [sub_inf, sub_self, sup_comm, ← posPart_def]]
      exact sup_le (sub_le_sub_right (hp.nonneg_of_nonneg he).2 _)
        (sub_nonneg.mpr (hq.nonneg_of_nonneg he).2)
    have hu_disj_diff : Disjoint u (p - (p ⊓ q)) :=
      disjoint_of_mem_principalBand hu_mem_q
        (disjoint_of_le_of_nonneg (sub_nonneg.mpr inf_le_left) (hq.nonneg_of_nonneg he).1
          hsub_compl le_rfl hq.symm).symm
    have hdiff_u_zero : principalBandProj (p - (p ⊓ q)) u = 0 :=
      (bandProj_eq_zero_iff _).mpr fun _ hs ↦
        (disjoint_of_mem_principalBand hs hu_disj_diff.symm).symm
    have hsplit_proj : u = principalBandProj (p ⊓ q) u + principalBandProj (p - (p ⊓ q)) u := by
      have hadd := principalBandProj_add_disjoint_pair hpq0 (sub_nonneg.mpr inf_le_left)
        (isFragment_inf_left he hp hq) u
      rw [add_sub_cancel, principalBandProj_def] at hadd
      have hBp := IsDedekindComplete.hasProjectionProperty ‹IsDedekindComplete E› _
        (isBand_principalBand p)
      have hproj_p := (bandProj_eq_self_iff hBp).mpr
        (bandProj_mem (principalBand p) hBp (principalBandProj q w))
      exact hproj_p.symm.trans hadd
    rw [hdiff_u_zero, add_zero] at hsplit_proj
    exact le_antisymm h1 (hsplit_proj ▸ bandProj_mono _ _ (hu_le_q.trans (bandProj_le _ _ hw)))
  rw [← posPart_sub_negPart x, map_sub, map_sub, map_sub,
    (hnonneg _ (posPart_nonneg x)).symm, (hnonneg _ (negPart_nonneg x)).symm]

/-- Projection onto `p ⊓ q` after `p` equals projection onto `p ⊓ q`. -/
theorem principalBandProj_inf_left {e p q : E} (he : 0 ≤ e)
    (hp : IsFragment p e) (hq : IsFragment q e) (x : E) :
    principalBandProj (p ⊓ q) (principalBandProj p x) = principalBandProj (p ⊓ q) x := by
  rw [principalBandProj_principalBandProj he (hp.inf_mem he hq) hp, inf_of_le_left inf_le_left]

/-- Projection onto `p ⊓ q` after `q` equals projection onto `p ⊓ q`. -/
theorem principalBandProj_inf_right {e p q : E} (he : 0 ≤ e)
    (hp : IsFragment p e) (hq : IsFragment q e) (x : E) :
    principalBandProj (p ⊓ q) (principalBandProj q x) = principalBandProj (p ⊓ q) x := by
  rw [principalBandProj_principalBandProj he (hp.inf_mem he hq) hq, inf_of_le_left inf_le_right]

omit [IsDedekindComplete E] in
/-- Every element of `principalOrderIdeal q` belongs to `principalBand q`. -/
theorem mem_principalBand_of_mem_principalOrderIdeal {q y : E} (hy : y ∈ principalOrderIdeal q) :
    y ∈ principalBand q := by
  obtain ⟨r, hr, hyr⟩ := mem_principalOrderIdeal_iff.mp hy
  refine (isBand_principalBand q).isOrderIdeal.mem_of_abs_le ?_
    ((principalBand q).smul_mem r ((isBand_principalBand q).isOrderIdeal.abs_mem
      (mem_principalBand_self q)))
  rw [abs_smul, abs_of_nonneg hr, abs_abs]
  exact hyr

/-- Band projection onto `p` vanishes on `principalOrderIdeal q` when `Disjoint p q`. -/
theorem principalBandProj_eq_zero_of_disjoint_of_mem_principalOrderIdeal {p q y : E}
    (hpq : Disjoint p q) (hy : y ∈ principalOrderIdeal q) : principalBandProj p y = 0 := by
  let _ : IsArchimedeanLatticeGroup E :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
  rw [principalBandProj_def, bandProj_eq_zero_iff]
  have hy_disj_p :=
    disjoint_of_mem_principalBand (mem_principalBand_of_mem_principalOrderIdeal hy) hpq.symm
  intro v hv
  rw [principalBand_eq_doubleDisjointComplement] at hv
  exact (hv y fun _ hz ↦ Set.mem_singleton_iff.mp hz ▸ hy_disj_p).symm

/-- If `x ∈ principalOrderIdeal e` and `hp : IsFragment p e`, then
`principalBandProj p x ∈ principalOrderIdeal p`. -/
theorem principalBandProj_mem_principalOrderIdeal {e p x : E}
    (hp : IsFragment p e) (hx : x ∈ principalOrderIdeal e) :
    principalBandProj p x ∈ principalOrderIdeal p := by
  obtain ⟨r, hr, hxr⟩ := mem_principalOrderIdeal_iff.mp hx
  refine mem_principalOrderIdeal_iff.mpr ⟨r, hr, ?_⟩
  set hBp := IsDedekindComplete.hasProjectionProperty ‹IsDedekindComplete E› _
    (isBand_principalBand p)
  rw [principalBandProj_def, bandProj_abs]
  have hpe_abs : |e| ≤ |p| + |e - p| := by simpa [add_sub_cancel] using abs_add_le p (e - p)
  have hp_self : bandProj (principalBand p) hBp |p| = |p| :=
    (bandProj_eq_self_iff hBp).mpr
      ((isBand_principalBand p).isOrderIdeal.abs_mem (mem_principalBand_self p))
  have hep_zero : bandProj (principalBand p) hBp |e - p| = 0 :=
    (bandProj_eq_zero_iff hBp).mpr fun v hv ↦
      (disjoint_of_mem_principalBand hv (disjoint_abs_right.mpr hp)).symm
  calc bandProj (principalBand p) hBp |x|
      ≤ bandProj (principalBand p) hBp (r • |e|) := bandProj_mono _ hBp hxr
    _ = r • bandProj (principalBand p) hBp |e| := map_smul (bandProj (principalBand p) hBp) r |e|
    _ ≤ r • bandProj (principalBand p) hBp (|p| + |e - p|) :=
        smul_le_smul_of_nonneg_left (bandProj_mono _ hBp hpe_abs) hr
    _ = r • (bandProj (principalBand p) hBp |p| + bandProj (principalBand p) hBp |e - p|) := by
        rw [map_add]
    _ = r • |p| := by rw [hp_self, hep_zero, add_zero]

/-- Band projection onto a fragment `u` of `x` fixes `x` at `u`: `principalBandProj u x = u`. -/
theorem principalBandProj_self_of_isFragment {x u : E} (hu : IsFragment u x) :
    principalBandProj u x = u :=
  compOf_def x u ▸ compOf_eq_self_of_isFragment hu

/-- Band projection onto `compOf p y` fixes `y` when `0 ≤ y ∈ principalOrderIdeal p`. -/
theorem principalBandProj_compOf_of_mem_principalOrderIdeal {p y : E} (hp : 0 ≤ p)
    (hy0 : 0 ≤ y) (hyI : y ∈ principalOrderIdeal p) :
    principalBandProj (compOf p y) y = y := by
  obtain ⟨r, hr, hyr⟩ := (mem_principalOrderIdeal_iff_of_nonneg hp).mp hyI
  rw [abs_of_nonneg hy0] at hyr
  have hdisj_compl : Disjoint y (p - compOf p y) :=
    (sub_bandProj_mem_disjointComplement (principalBand y) _ p y (mem_principalBand_self y)).symm
  have h0rhs : 0 ≤ r • (p - compOf p y) := smul_nonneg hr (sub_nonneg.mpr (compOf_le hp y))
  have hinf0 : y ⊓ (r • (p - compOf p y)) = 0 :=
    (disjoint_iff_of_nonneg hy0 h0rhs).mp (VectorLattice.disjoint_smul_right r hdisj_compl)
  have hy_le : y ≤ r • compOf p y := by
    calc y = y ⊓ (r • compOf p y + r • (p - compOf p y)) := by
          rw [← smul_add, add_sub_cancel]; exact (inf_eq_left.mpr hyr).symm
      _ ≤ (y ⊓ (r • compOf p y)) + (y ⊓ (r • (p - compOf p y))) := by
          rw [inf_comm y, inf_comm y, inf_comm y]
          exact inf_add_le_add_inf (smul_nonneg hr (compOf_nonneg hp y))
            (smul_nonneg hr (sub_nonneg.mpr (compOf_le hp y))) hy0
      _ ≤ r • compOf p y := by rw [hinf0, add_zero]; exact inf_le_right
  have hBand := IsDedekindComplete.hasProjectionProperty ‹IsDedekindComplete E› _
    (isBand_principalBand (compOf p y))
  rw [principalBandProj_def]
  exact (bandProj_eq_self_iff hBand).mpr
    ((isBand_principalBand (compOf p y)).isOrderIdeal.mem_of_nonneg_of_le hy0 hy_le
      ((principalBand (compOf p y)).smul_mem r (mem_principalBand_self (compOf p y))))

/-- Band projection onto a fragment `u` of `x` commutes with `compOf`. -/
theorem principalBandProj_compOf_eq_compOf {x u w : E} (hx : 0 ≤ x)
    (hu : IsFragment u x) (hw : 0 ≤ w) :
    principalBandProj u (compOf x w) = compOf u (principalBandProj u w) := by
  have h1 := (isOrderContinuous_principalBandProj u).orderTendsto
    (PaperLib.VectorLattice.OrderTendsto.of_monotone_isLUB
      (fun _ _ hmn ↦ inf_le_inf_left x (nsmul_le_nsmul_left hw hmn))
      (isLUB_inf_nsmul_compOf hx hw))
  have hseq_p : (principalBandProj u ∘ fun n : ℕ ↦ x ⊓ (n • w)) =
      fun n : ℕ ↦ u ⊓ (n • principalBandProj u w) := funext fun n ↦ by
    simp only [Function.comp_apply, (isLatticeHom_principalBandProj u).map_inf,
      principalBandProj_self_of_isFragment hu, map_nsmul]
  rw [hseq_p] at h1
  exact h1.unique (PaperLib.VectorLattice.OrderTendsto.of_monotone_isLUB
    (fun _ _ hmn ↦ inf_le_inf_left u (nsmul_le_nsmul_left (bandProj_nonneg _ _ hw) hmn))
    (isLUB_inf_nsmul_compOf (hu.nonneg_of_nonneg hx).1 (bandProj_nonneg _ _ hw)))

private lemma orderTendsto_idealPosMul_freudenthalStep {x a b : E} (hx : 0 ≤ x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haI : a ∈ principalOrderIdeal x)
    (hbI : b ∈ principalOrderIdeal x) :
    OrderTendsto (fun n ↦ idealPosMul x (freudenthalStep x a n) (freudenthalStep x b n))
      (idealPosMul x a b) := by
  let _ : IsArchimedeanLatticeGroup E :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
  obtain ⟨r₁, _, har₁⟩ := (mem_principalOrderIdeal_iff_of_nonneg hx).mp haI
  obtain ⟨r₂, _, hbr₂⟩ := (mem_principalOrderIdeal_iff_of_nonneg hx).mp hbI
  obtain ⟨M, hM⟩ := exists_nat_ge r₁; obtain ⟨N, hN⟩ := exists_nat_ge r₂
  have haM : a ≤ M • x := (le_abs_self a).trans (har₁.trans
    ((smul_le_smul_of_nonneg_right hM hx).trans_eq (Nat.cast_smul_eq_nsmul ℝ M x)))
  have hbN : b ≤ N • x := (le_abs_self b).trans (hbr₂.trans
    ((smul_le_smul_of_nonneg_right hN hx).trans_eq (Nat.cast_smul_eq_nsmul ℝ N x)))
  have hCpos : (0 : ℝ) < (N : ℝ) + M + 1 := by positivity
  refine OrderTendsto.of_forall_pos_nat_inv_smul hx fun n hn ↦ ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) hCpos)
    (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨max (max M N) k, fun m hm ↦ ?_⟩
  obtain ⟨hlo, hup⟩ := idealPosMul_freudenthalStep_error hx ha hb haM hbN
    ((le_max_left M N).trans (le_max_left _ k) |>.trans hm)
    ((le_max_right M N).trans (le_max_left _ k) |>.trans hm)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]
  exact (sub_le_iff_le_add'.mpr hup).trans (smul_le_smul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) (by norm_num)
      ((le_max_right _ k).trans hm)) hCpos.le).trans ((lt_div_iff₀ hCpos).mp hk).le) hx)

/-- Band projection onto a fragment `u` of `x` intertwines `idealPosMul x` with
`idealPosMul u`. -/
theorem principalBandProj_idealPosMul_of_isFragment {x u a b : E} (hx : 0 ≤ x)
    (hu : IsFragment u x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haI : a ∈ principalOrderIdeal x) (hbI : b ∈ principalOrderIdeal x) :
    principalBandProj u (idealPosMul x a b) =
      idealPosMul u (principalBandProj u a) (principalBandProj u b) := by
  have hu0 : 0 ≤ u := (hu.nonneg_of_nonneg hx).1
  have hstep_proj : ∀ (z : E) (n : ℕ),
      principalBandProj u (freudenthalStep x z n) =
        freudenthalStep u (principalBandProj u z) n := fun z n ↦ by
    rw [freudenthalStep_def, freudenthalStep_def, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, principalBandProj_compOf_eq_compOf hx hu (posPart_nonneg _)]
    congr 2
    rw [principalBandProj_def, bandProj_posPart, ← principalBandProj_def, map_sub, map_smul,
      principalBandProj_self_of_isFragment hu]
  have h1 := (isOrderContinuous_principalBandProj u).orderTendsto
    (orderTendsto_idealPosMul_freudenthalStep hx ha hb haI hbI)
  have hstep_mul : ∀ n : ℕ, principalBandProj u
      (idealPosMul x (freudenthalStep x a n) (freudenthalStep x b n)) =
      idealPosMul u (freudenthalStep u (principalBandProj u a) n)
        (freudenthalStep u (principalBandProj u b) n) := fun n ↦ by
    obtain ⟨m₁, c₁, p, hc₁, hp, hdisj₁, hsum₁, hst₁⟩ := freudenthalStep_isStep hx a n
    obtain ⟨m₂, c₂, q, hc₂, hq, hdisj₂, hsum₂, hst₂⟩ := freudenthalStep_isStep hx b n
    have hpu : freudenthalStep u (principalBandProj u a) n = ∑ i, c₁ i • (u ⊓ p i) := by
      rw [← hstep_proj a n, hst₁, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, principalBandProj_eq_inf_of_isFragment hx hu (hp i)]
    have hqu : freudenthalStep u (principalBandProj u b) n = ∑ j, c₂ j • (u ⊓ q j) := by
      rw [← hstep_proj b n, hst₂, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, principalBandProj_eq_inf_of_isFragment hx hu (hq j)]
    rw [hst₁, hst₂,
      idealPosMul_step_fn_step_fn hx c₁ hc₁ p hp hdisj₁ hsum₁ c₂ hc₂ q hq,
      map_sum, hpu, hqu]
    have hd_inf : ∀ {m : ℕ} (r : Fin m → E), (∀ i, IsFragment (r i) x) →
        (∀ i j, i ≠ j → Disjoint (r i) (r j)) →
        ∀ i j, i ≠ j → Disjoint (u ⊓ r i) (u ⊓ r j) := fun r hr hdr i j hij ↦
      disjoint_of_le_of_nonneg (le_inf hu0 ((hr i).nonneg_of_nonneg hx).1)
        (le_inf hu0 ((hr j).nonneg_of_nonneg hx).1) inf_le_right inf_le_right (hdr i j hij)
    have hs_inf : ∀ {m : ℕ} (r : Fin m → E), (∀ i, IsFragment (r i) x) →
        ∑ i, r i = x → ∑ i, (u ⊓ r i) = u := fun r hr hsr ↦ by
      simp_rw [← principalBandProj_eq_inf_of_isFragment hx hu (hr _)]
      rw [← map_sum, hsr, principalBandProj_self_of_isFragment hu]
    rw [idealPosMul_step_fn_step_fn hu0 c₁ hc₁ _ (fun i ↦ isFragment_inf_left hx hu (hp i))
        (hd_inf p hp hdisj₁) (hs_inf p hp hsum₁)
      c₂ hc₂ _ (fun j ↦ isFragment_inf_left hx hu (hq j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinf_eq : u ⊓ (p i ⊓ q j) = u ⊓ p i ⊓ (u ⊓ q j) := by
      rw [← inf_assoc (u ⊓ p i) u (q j), inf_right_comm u (p i) u, inf_idem, inf_assoc]
    rw [map_smul, principalBandProj_eq_inf_of_isFragment hx hu ((hp i).inf_mem hx (hq j)),
      hinf_eq]
  rw [show (principalBandProj u ∘ fun n ↦ idealPosMul x (freudenthalStep x a n)
      (freudenthalStep x b n)) = fun n ↦ idealPosMul u (freudenthalStep u (principalBandProj u a) n)
      (freudenthalStep u (principalBandProj u b) n) from funext hstep_mul] at h1
  exact h1.unique (orderTendsto_idealPosMul_freudenthalStep hu0 (bandProj_nonneg _ _ ha)
    (bandProj_nonneg _ _ hb) (principalBandProj_mem_principalOrderIdeal hu haI)
    (principalBandProj_mem_principalOrderIdeal hu hbI))

end BandProjLemmas

/-! ### Section 2: Orthogonal Partitions of Unity and Gluing -/

section OrthPartitions

/-- A *countable orthogonal partition of unity* for `e : E` is a sequence `(p_n)_{n ∈ ℕ}` of
pairwise disjoint fragments of `e` whose supremum in `E` is `e`. -/
@[ext]
structure CountableOrthPartition {E : Type*} [AddCommGroup E] [Lattice E] (e : E) where
  /-- Sequence of pairwise disjoint fragments of `e`. -/
  seq : ℕ → E
  /-- Each element `seq n` is a fragment of `e`. -/
  isFragment : ∀ n : ℕ, IsFragment (seq n) e
  /-- Distinct terms are disjoint. -/
  pairwiseDisjoint : ∀ m n : ℕ, m ≠ n → Disjoint (seq m) (seq n)
  /-- The supremum of `Set.range seq` in `E` equals `e`. -/
  isLUB_range : IsLUB (Set.range seq) e

/-- An *orthogonal partition of unity* for `e : E` is a nonempty set `carrier : Set E` of
pairwise disjoint fragments of `e` whose supremum in `E` is `e`. -/
@[ext]
structure OrthPartition {E : Type*} [AddCommGroup E] [Lattice E] (e : E) where
  /-- Set of pairwise disjoint fragments of `e`. -/
  carrier : Set E
  /-- `carrier` is nonempty. -/
  nonempty : carrier.Nonempty
  /-- Every element in `carrier` is a fragment of `e`. -/
  isFragment : ∀ p ∈ carrier, IsFragment p e
  /-- Distinct elements in `carrier` are disjoint. -/
  pairwiseDisjoint : carrier.Pairwise Disjoint
  /-- The supremum of `carrier` in `E` equals `e`. -/
  isLUB_carrier : IsLUB carrier e

namespace CountableOrthPartition

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- Every term of a countable orthogonal partition of `e ≥ 0` is nonnegative. -/
theorem nonneg {e : E} (P : CountableOrthPartition e) (he : 0 ≤ e) (n : ℕ) : 0 ≤ P.seq n :=
  ((P.isFragment n).nonneg_of_nonneg he).1

/-- Every term of a countable orthogonal partition of `e ≥ 0` is bounded above by `e`. -/
theorem le_unit {e : E} (P : CountableOrthPartition e) (he : 0 ≤ e) (n : ℕ) : P.seq n ≤ e :=
  ((P.isFragment n).nonneg_of_nonneg he).2

/-- Every term of a countable orthogonal partition of `e ≥ 0` lies in `principalOrderIdeal e`. -/
theorem mem_principalOrderIdeal [Module ℝ E] [PosSMulMono ℝ E] {e : E}
    (P : CountableOrthPartition e) (he : 0 ≤ e) (n : ℕ) :
    P.seq n ∈ principalOrderIdeal e :=
  (P.isFragment n).mem_principalOrderIdeal he

/-- The trivial countable orthogonal partition `(e, 0, 0, …)` for `e ≥ 0`. -/
def trivial {e : E} (he : 0 ≤ e) : CountableOrthPartition e where
  seq n := if n = 0 then e else 0
  isFragment n := by split_ifs; exacts [isFragment_self e, isFragment_zero e]
  pairwiseDisjoint m n hmn := by
    split_ifs with hm hn
    · exact absurd (hm.trans hn.symm) hmn
    · exact disjoint_zero_right e
    · exact disjoint_zero_left e
    · exact disjoint_zero_left 0
  isLUB_range := ⟨by rintro _ ⟨n, rfl⟩; dsimp only; split_ifs; exacts [le_rfl, he],
    fun _ hw ↦ by simpa using hw ⟨0, rfl⟩⟩

/-- Common refinement of two countable orthogonal partitions via Cantor pairing `Nat.unpair`. -/
def refine {e : E} (he : 0 ≤ e) (P Q : CountableOrthPartition e) : CountableOrthPartition e where
  seq k := P.seq (Nat.unpair k).1 ⊓ Q.seq (Nat.unpair k).2
  isFragment k := (P.isFragment _).inf_mem he (Q.isFragment _)
  pairwiseDisjoint j k hjk := by
    have hp : (Nat.unpair j).1 ≠ (Nat.unpair k).1 ∨ (Nat.unpair j).2 ≠ (Nat.unpair k).2 := by
      by_contra! h
      exact hjk (by rw [← Nat.pair_unpair j, ← Nat.pair_unpair k, h.1, h.2])
    have h0j := le_inf (P.nonneg he (Nat.unpair j).1) (Q.nonneg he (Nat.unpair j).2)
    have h0k := le_inf (P.nonneg he (Nat.unpair k).1) (Q.nonneg he (Nat.unpair k).2)
    rcases hp with h1 | h2
    · exact disjoint_of_le_of_nonneg h0j h0k inf_le_left inf_le_left (P.pairwiseDisjoint _ _ h1)
    · exact disjoint_of_le_of_nonneg h0j h0k inf_le_right inf_le_right (Q.pairwiseDisjoint _ _ h2)
  isLUB_range := by
    refine ⟨by rintro _ ⟨k, rfl⟩; exact inf_le_of_left_le (P.le_unit he _), fun w hw ↦ ?_⟩
    refine P.isLUB_range.2 ?_
    rintro _ ⟨i, rfl⟩
    have hlub_i := isLUB_image_inf_left Q.isLUB_range (P.seq i)
    rw [inf_eq_left.mpr (P.le_unit he i)] at hlub_i
    refine hlub_i.2 ?_
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact (by rw [Nat.unpair_pair] : P.seq i ⊓ Q.seq j =
      P.seq (Nat.unpair (Nat.pair i j)).1 ⊓ Q.seq (Nat.unpair (Nat.pair i j)).2).trans_le
      (hw ⟨Nat.pair i j, rfl⟩)

/-- Left refinement bound `(P.refine he Q).seq k ≤ P.seq (Nat.unpair k).1`. -/
theorem refine_left_le {e : E} (he : 0 ≤ e) (P Q : CountableOrthPartition e) (k : ℕ) :
    (P.refine he Q).seq k ≤ P.seq (Nat.unpair k).1 := inf_le_left

/-- Right refinement bound `(P.refine he Q).seq k ≤ Q.seq (Nat.unpair k).2`. -/
theorem refine_right_le {e : E} (he : 0 ≤ e) (P Q : CountableOrthPartition e) (k : ℕ) :
    (P.refine he Q).seq k ≤ Q.seq (Nat.unpair k).2 := inf_le_right

/-- View a countable orthogonal partition as a set-indexed `OrthPartition e`. -/
def toOrthPartition {e : E} (P : CountableOrthPartition e) : OrthPartition e where
  carrier := Set.range P.seq
  nonempty := ⟨P.seq 0, 0, rfl⟩
  isFragment := by rintro _ ⟨n, rfl⟩; exact P.isFragment n
  pairwiseDisjoint := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    exact P.pairwiseDisjoint m n fun h ↦ hne (congrArg P.seq h)
  isLUB_carrier := P.isLUB_range

end CountableOrthPartition

namespace OrthPartition

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- Every member of an orthogonal partition of `e ≥ 0` is nonnegative. -/
theorem nonneg {e : E} (P : OrthPartition e) (he : 0 ≤ e) {p : E} (hp : p ∈ P.carrier) : 0 ≤ p :=
  ((P.isFragment p hp).nonneg_of_nonneg he).1

/-- Every member of an orthogonal partition of `e ≥ 0` is bounded above by `e`. -/
theorem le_unit {e : E} (P : OrthPartition e) (he : 0 ≤ e) {p : E} (hp : p ∈ P.carrier) : p ≤ e :=
  ((P.isFragment p hp).nonneg_of_nonneg he).2

/-- The trivial singleton orthogonal partition `{e}`. -/
def trivial (e : E) : OrthPartition e where
  carrier := {e}
  nonempty := ⟨e, rfl⟩
  isFragment _ hp := Set.mem_singleton_iff.mp hp ▸ isFragment_self e
  pairwiseDisjoint _ hx _ hy hne := absurd (hx.trans hy.symm) hne
  isLUB_carrier := isLUB_singleton

/-- Common refinement `Set.image2 (· ⊓ ·) P.carrier Q.carrier` of two orthogonal partitions. -/
def refine {e : E} (he : 0 ≤ e) (P Q : OrthPartition e) : OrthPartition e where
  carrier := Set.image2 (· ⊓ ·) P.carrier Q.carrier
  nonempty := P.nonempty.image2 Q.nonempty
  isFragment := by
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact (P.isFragment p hp).inf_mem he (Q.isFragment q hq)
  pairwiseDisjoint := by
    rintro _ ⟨p₁, hp₁, q₁, hq₁, rfl⟩ _ ⟨p₂, hp₂, q₂, hq₂, rfl⟩ hne
    have h0₁ := le_inf (P.nonneg he hp₁) (Q.nonneg he hq₁)
    have h0₂ := le_inf (P.nonneg he hp₂) (Q.nonneg he hq₂)
    by_cases hp : p₁ = p₂
    · exact disjoint_of_le_of_nonneg h0₁ h0₂ inf_le_right inf_le_right
        (Q.pairwiseDisjoint hq₁ hq₂ fun hq ↦ hne (by rw [hp, hq]))
    · exact disjoint_of_le_of_nonneg h0₁ h0₂ inf_le_left inf_le_left
        (P.pairwiseDisjoint hp₁ hp₂ hp)
  isLUB_carrier := by
    refine ⟨by rintro _ ⟨p, hp, _, _, rfl⟩; exact inf_le_of_left_le (P.le_unit he hp),
      fun w hw ↦ P.isLUB_carrier.2 fun p hp ↦ ?_⟩
    have hlub := isLUB_image_inf_left Q.isLUB_carrier p
    rw [inf_eq_left.mpr (P.le_unit he hp)] at hlub
    exact hlub.2 (by rintro _ ⟨q, hq, rfl⟩; exact hw ⟨p, hp, q, hq, rfl⟩)

end OrthPartition

section PartitionRecovery

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]

/-- If `principalBandProj p x = principalBandProj p y` for all `p ∈ P.carrier`, then
`principalBandProj e x = principalBandProj e y`. -/
theorem principalBandProj_eq_of_orthPartition_eq {e : E} (he : 0 ≤ e) (P : OrthPartition e)
    {x y : E} (h : ∀ p ∈ P.carrier, principalBandProj p x = principalBandProj p y) :
    principalBandProj e x = principalBandProj e y := by
  let _ : IsArchimedeanLatticeGroup E :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
  set u := |x - y|
  have hu0 : 0 ≤ u := abs_nonneg (x - y)
  have hu_disj : ∀ p ∈ P.carrier, u ⊓ p = 0 := fun p hp ↦ by
    have h0 : principalBandProj p u = 0 := by
      dsimp only [u]
      rw [principalBandProj_def, ← bandProj_abs, ← principalBandProj_def, map_sub, h p hp,
        sub_self, abs_zero]
    exact (disjoint_iff_of_nonneg hu0 (P.nonneg he hp)).mp
      ((bandProj_eq_zero_iff _).mp h0 p (mem_principalBand_self p))
  have hue0 : u ⊓ e = 0 :=
    le_antisymm ((isLUB_image_inf_left P.isLUB_carrier u).2
      (by rintro _ ⟨p, hp, rfl⟩; exact (hu_disj p hp).le)) (le_inf hu0 he)
  have hue_disj : u ∈ disjointComplement (principalBand e : Set E) := by
    intro v hv
    rw [principalBand_eq_doubleDisjointComplement] at hv
    exact (hv u fun _ hz ↦ Set.mem_singleton_iff.mp hz ▸
      (disjoint_iff_of_nonneg hu0 he).mpr hue0).symm
  have habs_proj : |principalBandProj e (x - y)| = 0 := by
    rw [principalBandProj_def, bandProj_abs, ← principalBandProj_def]
    exact (bandProj_eq_zero_iff _).mpr hue_disj
  have hsub0 : principalBandProj e (x - y) = 0 :=
    le_antisymm ((le_abs_self _).trans_eq habs_proj)
      (neg_nonpos.mp ((neg_le_abs _).trans_eq habs_proj))
  rw [map_sub, sub_eq_zero] at hsub0; exact hsub0

/-- Uniqueness of orthogonal recovery for weak order unit `e` over an `OrthPartition e`. -/
theorem eq_of_orthPartition_proj_eq {e : E} (he : IsWeakOrderUnit e) (P : OrthPartition e)
    {x y : E} (h : ∀ p ∈ P.carrier, principalBandProj p x = principalBandProj p y) :
    x = y := by
  have heq := principalBandProj_eq_of_orthPartition_eq he.nonneg P h
  rwa [he.principalBandProj_self, he.principalBandProj_self] at heq

/-- Uniqueness of orthogonal recovery for weak order unit `e` over a `CountableOrthPartition e`. -/
theorem eq_of_principalBandProj_partition_eq {e : E} (he : IsWeakOrderUnit e)
    (P : CountableOrthPartition e) {x y : E}
    (h : ∀ n : ℕ, principalBandProj (P.seq n) x = principalBandProj (P.seq n) y) :
    x = y :=
  eq_of_orthPartition_proj_eq he P.toOrthPartition (by rintro _ ⟨n, rfl⟩; exact h n)

/-- For `0 ≤ e`, `0 ≤ x`, and `P : CountableOrthPartition e`, `principalBandProj e x` is the
least upper bound of `{principalBandProj (P.seq n) x | n : ℕ}`. -/
theorem isLUB_principalBandProj_of_nonneg {e : E} (he : 0 ≤ e)
    (P : CountableOrthPartition e) {x : E} (hx : 0 ≤ x) :
    IsLUB (Set.range fun n : ℕ ↦ principalBandProj (P.seq n) x) (principalBandProj e x) := by
  set u := principalBandProj e x
  have hu0 : 0 ≤ u := bandProj_nonneg _ _ hx
  refine ⟨by rintro _ ⟨n, rfl⟩
             exact principalBandProj_mono_left (P.nonneg he n) (P.le_unit he n) hx,
    fun w hw ↦ ?_⟩
  set w' := w ⊓ u; set z := u - w'
  have hz0 : 0 ≤ z := sub_nonneg.mpr inf_le_right
  have hz_le_u : z ≤ u := sub_le_self u (le_inf ((bandProj_nonneg _ _ hx).trans (hw ⟨0, rfl⟩)) hu0)
  have hproj_z : ∀ n : ℕ, principalBandProj (P.seq n) z = 0 := fun n ↦ by
    have hpn_u : principalBandProj (P.seq n) u = principalBandProj (P.seq n) x :=
      (principalBandProj_principalBandProj he (P.isFragment n) (isFragment_self e) x).trans
        (by rw [inf_eq_left.mpr (P.le_unit he n)])
    have hpn_le : principalBandProj (P.seq n) x ≤ w' :=
      le_inf (hw ⟨n, rfl⟩)
        (hpn_u ▸ principalBandProj_mono_left (P.nonneg he n) (P.le_unit he n) hx)
    have hpn_w' : principalBandProj (P.seq n) w' = principalBandProj (P.seq n) u :=
      le_antisymm (bandProj_mono _ _ inf_le_right)
        (hpn_u.symm ▸ (by
          rw [principalBandProj_def,
            ← (bandProj_eq_self_iff
              (IsDedekindComplete.hasProjectionProperty ‹IsDedekindComplete E› _
                (isBand_principalBand (P.seq n)))).mpr
              (bandProj_mem (principalBand (P.seq n)) _ x)]
          exact bandProj_mono _ _ hpn_le))
    rw [map_sub, hpn_w', sub_self]
  have he_z0 : principalBandProj e z = 0 := by
    have h := principalBandProj_eq_of_orthPartition_eq he P.toOrthPartition (x := z) (y := 0)
      (by rintro _ ⟨n, rfl⟩; simp [hproj_z n])
    simpa using h
  have hz_band : z ∈ principalBand e :=
    (isBand_principalBand e).isOrderIdeal.mem_of_nonneg_of_le hz0 hz_le_u (bandProj_mem _ _ x)
  have hze : principalBandProj e z = z :=
    (bandProj_eq_self_iff
      (IsDedekindComplete.hasProjectionProperty ‹IsDedekindComplete E› _
        (isBand_principalBand e))).mpr hz_band
  exact (sub_eq_zero.mp (hze.symm.trans he_z0)) ▸ inf_le_left

private lemma principalBandProj_latticeSup_eq_of_disjoint {ι : Type*} [Nonempty ι] {p : ι → E}
    {sec : ι → E} (hp0 : ∀ i, 0 ≤ p i) (h0 : ∀ i, 0 ≤ sec i)
    (hmem : ∀ i, sec i ∈ principalBand (p i)) (hdisj : ∀ i j, i ≠ j → Disjoint (p i) (p j))
    (hbdd : BddAbove (Set.range sec)) (i : ι) :
    principalBandProj (p i) (latticeSup (Set.range sec)) = sec i := by
  let _ : IsArchimedeanLatticeGroup E :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
  set u := latticeSup (Set.range sec)
  have hu_lub : IsLUB (Set.range sec) u :=
    isLUB_latticeSup (IsDedekindComplete.exists_isLUB (Set.range_nonempty sec) hbdd)
  refine le_antisymm ?_ (by
    rw [principalBandProj_def,
      ← (bandProj_eq_self_iff
        (IsDedekindComplete.hasProjectionProperty ‹IsDedekindComplete E› _
          (isBand_principalBand (p i)))).mpr (hmem i)]
    exact bandProj_mono (principalBand (p i)) _ (hu_lub.1 ⟨i, rfl⟩))
  set v := principalBandProj (p i) u
  have hv0 : 0 ≤ v := bandProj_nonneg _ _ ((h0 i).trans (hu_lub.1 ⟨i, rfl⟩))
  have hv_lub := isLUB_inf_nsmul_compOf hv0 (hp0 i)
  rw [compOf_def, principalBandProj_def] at hv_lub
  have hBi := IsDedekindComplete.hasProjectionProperty ‹IsDedekindComplete E› _
    (isBand_principalBand (p i))
  have hv_fix : bandProj (principalBand (p i)) hBi v = v :=
    (bandProj_eq_self_iff hBi).mpr (bandProj_mem (principalBand (p i)) hBi u)
  rw [hv_fix] at hv_lub
  refine hv_lub.2 ?_
  rintro _ ⟨k, rfl⟩
  refine (inf_le_inf_right _ (bandProj_le _ _ ((h0 i).trans (hu_lub.1 ⟨i, rfl⟩)))).trans
    ((isLUB_image_inf_right hu_lub (k • p i)).2 ?_)
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  by_cases hji : j = i
  · subst hji; exact inf_le_left
  · have hdisj_ji := disjoint_of_mem_principalBand (hmem j) (hdisj j i hji)
    exact ((disjoint_iff_of_nonneg (h0 j) (nsmul_nonneg (hp0 i) k)).mp
      (by simpa [Nat.cast_smul_eq_nsmul] using disjoint_smul_right (k : ℝ) hdisj_ji)).trans_le
      (h0 i)

/-- Orthogonal gluing over `OrthPartition e`: a bounded nonnegative family `sec : P.carrier → E`
with `sec p ∈ principalBand p` glues to `u = latticeSup (Set.range sec)` satisfying
`principalBandProj p u = sec p` for all `p ∈ P.carrier`. -/
theorem exists_glue_of_orthPartition {e : E} (he : 0 ≤ e) (P : OrthPartition e)
    (sec : P.carrier → E) (h0 : ∀ p : P.carrier, 0 ≤ sec p)
    (hmem : ∀ p : P.carrier, sec p ∈ principalBand p.val)
    (hbdd : BddAbove (Set.range sec)) :
    ∃ u : E, IsLUB (Set.range sec) u ∧ ∀ p : P.carrier, principalBandProj p.val u = sec p := by
  have : Nonempty P.carrier := P.nonempty.to_subtype
  exact ⟨latticeSup (Set.range sec),
    isLUB_latticeSup (IsDedekindComplete.exists_isLUB (Set.range_nonempty sec) hbdd),
    principalBandProj_latticeSup_eq_of_disjoint (fun p ↦ P.nonneg he p.property) h0 hmem
      (fun p q hpq ↦ P.pairwiseDisjoint p.property q.property (Subtype.coe_ne_coe.mpr hpq)) hbdd⟩

/-- Orthogonal gluing over `CountableOrthPartition e`: for `0 ≤ x n ∈ principalBand (P.seq n)`
bounded above, the partial sums `∑ k ∈ Finset.range n, x k` converge to `u` with
`principalBandProj (P.seq n) u = x n`. -/
theorem exists_glue_of_partition {e : E} (he : 0 ≤ e) (P : CountableOrthPartition e)
    (x : ℕ → E) (hx0 : ∀ n, 0 ≤ x n) (hx_mem : ∀ n, x n ∈ principalBand (P.seq n))
    (hbdd : BddAbove (Set.range fun n ↦ ∑ k ∈ Finset.range n, x k)) :
    ∃ u : E, IsLUB (Set.range fun n ↦ ∑ k ∈ Finset.range n, x k) u ∧
      ∀ n : ℕ, principalBandProj (P.seq n) u = x n := by
  let _ : IsArchimedeanLatticeGroup E :=
    IsDedekindComplete.isArchimedeanLatticeGroup ‹IsDedekindComplete E›
  have hbdd_x : BddAbove (Set.range x) := by
    obtain ⟨B, hB⟩ := hbdd
    exact ⟨B, by rintro _ ⟨n, rfl⟩; exact (Finset.single_le_sum (fun k _ ↦ hx0 k)
      (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (hB ⟨n + 1, rfl⟩)⟩
  set u := latticeSup (Set.range x)
  have hu_lub : IsLUB (Set.range x) u :=
    isLUB_latticeSup (IsDedekindComplete.exists_isLUB (Set.range_nonempty x) hbdd_x)
  have hsum_le : ∀ n : ℕ, ∑ k ∈ Finset.range n, x k ≤ u := fun n ↦ by
    induction n with
    | zero => simpa using (hx0 0).trans (hu_lub.1 ⟨0, rfl⟩)
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hdisj : Disjoint (∑ k ∈ Finset.range n, x k) (x n) := by
        have haux : ∀ m : ℕ, m ≤ n → Disjoint (∑ k ∈ Finset.range m, x k) (x n) := fun m hm ↦ by
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ]
            refine disjoint_add_left (ihm (Nat.le_of_succ_le hm)) ?_
            have hd_mn := P.pairwiseDisjoint m n (by omega)
            exact (disjoint_of_mem_principalBand (hx_mem n)
              (disjoint_of_mem_principalBand (hx_mem m) hd_mn).symm).symm
        exact haux n le_rfl
      rw [add_eq_sup_of_disjoint_of_nonneg (Finset.sum_nonneg fun k _ ↦ hx0 k) (hx0 n) hdisj]
      exact sup_le ih (hu_lub.1 ⟨n, rfl⟩)
  exact ⟨u, ⟨by rintro _ ⟨n, rfl⟩; exact hsum_le n, fun w hw ↦ hu_lub.2 (by
      rintro _ ⟨n, rfl⟩
      exact (Finset.single_le_sum (fun k _ ↦ hx0 k)
        (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans (hw ⟨n + 1, rfl⟩))⟩,
    principalBandProj_latticeSup_eq_of_disjoint (P.nonneg he) hx0 hx_mem P.pairwiseDisjoint hbdd_x⟩

end PartitionRecovery

end OrthPartitions

end VectorLattice
