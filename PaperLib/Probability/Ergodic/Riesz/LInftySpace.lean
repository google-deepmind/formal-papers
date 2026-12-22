module

public import PaperLib.Probability.Ergodic.Riesz.LpSpace

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Riesz-Space $L^\infty(T)$ Space, Averaging, and Hölder Inequality

Following Azouzi and Trabelsi (*$L_p$-spaces with respect to conditional expectation on Riesz
spaces*, J. Math. Anal. Appl. 447 (2017), 798–816), for a conditional Riesz triple `(E, e, T)`
with universal completion `E^u = UniversalCompletion e hT.nonneg_unit`, this module develops the
space $L^\infty(T)$ and its vector-valued norm:

1. **The space $L^\infty(T)$ (`hT.lInftySpace`, `hT.lInftyNorm`)**:
   `hT.lInftySpace` is the order ideal `{f : E^u | ∃ u ∈ LinearMap.range hT.extCondExp, |f| ≤ u.1}`,
   equipped with the `E^u`-valued norm
   `hT.lInftyNorm f = latticeInf {w | (∃ u ∈ LinearMap.range hT.extCondExp, u.1 = w) ∧ |f| ≤ w}`.
   It contains `principalOrderIdeal (1 : E^u)` and `LinearMap.range hT.extCondExp`, embeds into
   `hT.lpSpace p` for every `1 ≤ p`, and `hT.lInftyNorm f` is attained in
   `LinearMap.range hT.extCondExp`.
2. **Pull-out averaging and $L^\infty(T)$–$L^1(T)$ Hölder inequality**:
   For `u ∈ LinearMap.range hT.extCondExp` and `g ∈ hT.l1Space`, `u.1 * g ∈ hT.l1Space` and
   `(hT.extCondExp ⟨u.1 * g, _⟩).1 = u.1 * (hT.extCondExp ⟨g, _⟩).1`, yielding
   `|(hT.extCondExp ⟨f * g, hfg⟩).1| ≤ hT.lInftyNorm f * hT.lpNorm 1 g` for all
   `f ∈ hT.lInftySpace`, `g ∈ hT.l1Space` (`ConditionalRieszTriple.holder_lInfty_l1`).

## Main declarations

- `VectorLattice.ConditionalRieszTriple.lInftySpace`,
  `VectorLattice.ConditionalRieszTriple.lInftySpace_def`,
  `VectorLattice.ConditionalRieszTriple.mem_lInftySpace_iff`,
  `VectorLattice.ConditionalRieszTriple.isOrderIdeal_lInftySpace`,
  `VectorLattice.ConditionalRieszTriple.instIsVectorSublatticeLInftySpace`,
  `VectorLattice.ConditionalRieszTriple.isRegularSublattice_lInftySpace`,
  `VectorLattice.ConditionalRieszTriple.lInftySpace_le_l1Space`,
  `VectorLattice.ConditionalRieszTriple.principalOrderIdeal_one_le_lInftySpace`,
  `VectorLattice.ConditionalRieszTriple.univEmbed_mem_lInftySpace`,
  `VectorLattice.ConditionalRieszTriple.range_extCondExp_mem_lInftySpace`,
  `VectorLattice.ConditionalRieszTriple.extCondExp_mem_lInftySpace`,
  `VectorLattice.ConditionalRieszTriple.range_extCondExp_univRpow_mem_l1Cone`,
  `VectorLattice.ConditionalRieszTriple.lInftySpace_le_lpSpace`
- `VectorLattice.ConditionalRieszTriple.lInftyNorm`,
  `VectorLattice.ConditionalRieszTriple.lInftyNorm_def`,
  `VectorLattice.ConditionalRieszTriple.isGLB_lInftyNorm`,
  `VectorLattice.ConditionalRieszTriple.lInftyNorm_nonneg`,
  `VectorLattice.ConditionalRieszTriple.abs_le_lInftyNorm`,
  `VectorLattice.ConditionalRieszTriple.lInftyNorm_le_of_abs_le_mem_range`,
  `VectorLattice.ConditionalRieszTriple.lInftyNorm_le_of_abs_le_smul`,
  `VectorLattice.ConditionalRieszTriple.lInftyNorm_mem_range_extCondExp`
- `VectorLattice.ConditionalRieszTriple.extCondExpPos_mul_of_mem_range_extCondExp`,
  `VectorLattice.ConditionalRieszTriple.mul_mem_l1Space_of_mem_range_extCondExp`,
  `VectorLattice.ConditionalRieszTriple.extCondExp_mul_of_mem_range_extCondExp`,
  `VectorLattice.ConditionalRieszTriple.holder_lInfty_l1`

## References

* Youssef Azouzi, Marwa Masmoudi, *Some characterizations of ergodicity in Riesz spaces*,
  arXiv:2312.12454 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace VectorLattice

open PaperLib.VectorLattice

section Helpers

private lemma isGLB_inf_of_bdd_li {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X]
    [IsDedekindComplete X] {S : Set X} (hne : S.Nonempty) (hbdd : BddBelow S) :
    IsGLB S (latticeInf S) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨b, hb⟩ := hbdd
  have hex : ∃ a, IsGLB S a := by
    obtain ⟨u, hu⟩ := IsDedekindComplete.exists_isLUB (S := Neg.neg '' S)
      ⟨-x₀, x₀, hx₀, rfl⟩ ⟨-b, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hb hx)⟩
    refine ⟨-u, ⟨fun x hx ↦ neg_le.mp (hu.1 ⟨x, hx, rfl⟩), fun w hw ↦ le_neg.mp (hu.2 ?_)⟩⟩
    rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hw hx)
  exact isGLB_latticeInf hex

private lemma isLUB_sup_of_bdd_li {X : Type*} [PartialOrder X] [Zero X] [IsDedekindComplete X]
    {S : Set X} (hne : S.Nonempty) (hbdd : BddAbove S) : IsLUB S (latticeSup S) :=
  isLUB_latticeSup (IsDedekindComplete.exists_isLUB hne hbdd)

private lemma isLUB_inf_nsmul_unit_li {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsArchimedeanLatticeGroup X]
    {e u : X} (he : IsWeakOrderUnit e) (hu : 0 ≤ u) :
    IsLUB (Set.range fun n : ℕ ↦ u ⊓ ((n : ℝ) • e)) u := by
  simpa only [Nat.cast_smul_eq_nsmul ℝ] using he.isLUB_inf_nsmul hu

private lemma isLUB_mul_left_univ {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e : E} {he : 0 ≤ e} {ι : Type*} {x : ι → UniversalCompletion e he}
    {a w : UniversalCompletion e he} (hw : 0 ≤ w) (hlub : IsLUB (Set.range x) a) :
    IsLUB (Set.range fun i ↦ w * x i) (w * a) := by
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e he) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  refine ⟨by rintro _ ⟨i, rfl⟩; exact mul_mono_left hw (hlub.1 ⟨i, rfl⟩), fun b hb ↦ ?_⟩
  have hS_glb : IsGLB (Set.range fun i ↦ a - x i) 0 := by
    refine ⟨by rintro _ ⟨i, rfl⟩; exact sub_nonneg.mpr (hlub.1 ⟨i, rfl⟩), fun v hv ↦ ?_⟩
    have hub : a - v ∈ upperBounds (Set.range x) := by
      rintro _ ⟨i, rfl⟩; exact le_sub_comm.mp (hv ⟨i, rfl⟩)
    have h1 := sub_le_sub_left (hlub.2 hub) a
    rwa [sub_sub_cancel, sub_self] at h1
  have hglb_m := IsFAlgebra.isGLB_mul_left hS_glb hw
  rw [mul_zero] at hglb_m
  refine sub_nonpos.mp (hglb_m.2 ?_)
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  dsimp only
  rw [mul_sub]
  exact sub_le_sub_left (hb ⟨i, rfl⟩) (w * a)

private lemma isLUB_mul_right_univ {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E]
    {e : E} {he : 0 ≤ e} {ι : Type*} {x : ι → UniversalCompletion e he}
    {a w : UniversalCompletion e he} (hw : 0 ≤ w) (hlub : IsLUB (Set.range x) a) :
    IsLUB (Set.range fun i ↦ x i * w) (a * w) := by
  simpa only [mul_comm _ w] using isLUB_mul_left_univ hw hlub

end Helpers

section LInftySpaceDef

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {T : E →ₗ[ℝ] E}

/-- The space $L^\infty(T) = \{f \in L^1(T) \mid \exists u \in \mathrm{ran}(\widehat{T}),\,
|f| \le u\}$ of conditional-expectation-bounded elements in `UniversalCompletion e hT.nonneg_unit`
(Azouzi–Trabelsi 2017). -/
@[expose]
def ConditionalRieszTriple.lInftySpace (hT : ConditionalRieszTriple E e T) :
    Submodule ℝ (UniversalCompletion e hT.nonneg_unit) where
  carrier := {f | ∃ u : ↥hT.l1Space, u ∈ LinearMap.range hT.extCondExp ∧ |f| ≤ u.val}
  zero_mem' := ⟨0, (LinearMap.range hT.extCondExp).zero_mem, by simp⟩
  add_mem' {f g} hf hg := by
    obtain ⟨u, huR, hfu⟩ := hf
    obtain ⟨v, hvR, hgv⟩ := hg
    exact ⟨u + v, (LinearMap.range hT.extCondExp).add_mem huR hvR,
      (abs_add_le f g).trans (add_le_add hfu hgv)⟩
  smul_mem' r {f} hf := by
    obtain ⟨u, huR, hfu⟩ := hf
    refine ⟨|r| • u, (LinearMap.range hT.extCondExp).smul_mem |r| huR, ?_⟩
    change |r • f| ≤ (|r| • u).val
    rw [abs_smul]
    exact smul_le_smul_of_nonneg_left hfu (abs_nonneg r)

/-- Definitional unfolding of `ConditionalRieszTriple.lInftySpace`. -/
lemma ConditionalRieszTriple.lInftySpace_def (hT : ConditionalRieszTriple E e T) :
    (hT.lInftySpace : Set (UniversalCompletion e hT.nonneg_unit)) =
      {f | ∃ u : ↥hT.l1Space, u ∈ LinearMap.range hT.extCondExp ∧ |f| ≤ u.val} := rfl

/-- Membership characterization of `hT.lInftySpace`. -/
@[simp, grind =]
lemma ConditionalRieszTriple.mem_lInftySpace_iff (hT : ConditionalRieszTriple E e T)
    {f : UniversalCompletion e hT.nonneg_unit} :
    f ∈ hT.lInftySpace ↔
      ∃ u : ↥hT.l1Space, u ∈ LinearMap.range hT.extCondExp ∧ |f| ≤ u.val :=
  Iff.rfl

/-- `hT.lInftySpace` is an order ideal in `UniversalCompletion e hT.nonneg_unit`. -/
theorem ConditionalRieszTriple.isOrderIdeal_lInftySpace (hT : ConditionalRieszTriple E e T) :
    IsOrderIdeal hT.lInftySpace :=
  isOrderIdeal_iff.mpr fun {f g} hfg hg ↦ by
    obtain ⟨u, huR, hgu⟩ := (ConditionalRieszTriple.mem_lInftySpace_iff hT).mp hg
    exact (ConditionalRieszTriple.mem_lInftySpace_iff hT).mpr ⟨u, huR, hfg.trans hgu⟩

/-- `hT.lInftySpace` is a vector sublattice of `UniversalCompletion e hT.nonneg_unit`. -/
instance ConditionalRieszTriple.instIsVectorSublatticeLInftySpace
    (hT : ConditionalRieszTriple E e T) : IsVectorSublattice hT.lInftySpace :=
  PaperLib.VectorLattice.IsOrderIdeal.isVectorSublattice
    (ConditionalRieszTriple.isOrderIdeal_lInftySpace hT)

/-- `hT.lInftySpace` is a regular sublattice of `UniversalCompletion e hT.nonneg_unit`. -/
theorem ConditionalRieszTriple.isRegularSublattice_lInftySpace
    (hT : ConditionalRieszTriple E e T) : IsRegularVectorSublattice hT.lInftySpace :=
  PaperLib.VectorLattice.IsOrderIdeal.isRegularVectorSublattice
    (ConditionalRieszTriple.isOrderIdeal_lInftySpace hT)

/-- Inclusion $L^\infty(T) \subseteq L^1(T)$. -/
theorem ConditionalRieszTriple.lInftySpace_le_l1Space (hT : ConditionalRieszTriple E e T) :
    hT.lInftySpace ≤ hT.l1Space := by
  intro f hf
  obtain ⟨u, _, hfu⟩ := (ConditionalRieszTriple.mem_lInftySpace_iff hT).mp hf
  have hu0 : (0 : UniversalCompletion e hT.nonneg_unit) ≤ u.val := (abs_nonneg f).trans hfu
  rw [ConditionalRieszTriple.mem_l1Space_iff]
  refine ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT (abs_nonneg f) ?_ u.property
  rwa [abs_of_nonneg hu0]

/-- `(principalOrderIdeal 1).toSubmodule` is contained in `hT.lInftySpace`. -/
theorem ConditionalRieszTriple.principalOrderIdeal_one_le_lInftySpace
    (hT : ConditionalRieszTriple E e T) :
    (principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit)).toSubmodule ≤
      hT.lInftySpace := by
  intro f hf
  obtain ⟨r, hr0, hr⟩ :=
    (mem_principalOrderIdeal_iff_of_nonneg instIsWeakOrderUnitOneUniversalCompletion.nonneg).mp hf
  refine (ConditionalRieszTriple.mem_lInftySpace_iff hT).mpr ⟨r • hT.l1Unit, ?_, hr⟩
  exact (LinearMap.range hT.extCondExp).smul_mem r
    (ConditionalRieszTriple.conditionalRieszTriple_extCondExp hT).unit_mem_range

/-- Every element of `principalOrderIdeal e` embeds into `hT.lInftySpace`. -/
theorem ConditionalRieszTriple.univEmbed_mem_lInftySpace (hT : ConditionalRieszTriple E e T)
    [IsWeakOrderUnit e] {x : E} (hx : x ∈ principalOrderIdeal e) :
    univEmbed e x ∈ hT.lInftySpace := by
  obtain ⟨r, hr0, hr⟩ := (mem_principalOrderIdeal_iff_of_nonneg hT.nonneg_unit).mp hx
  refine ConditionalRieszTriple.principalOrderIdeal_one_le_lInftySpace hT
    ((mem_principalOrderIdeal_iff_of_nonneg instIsWeakOrderUnitOneUniversalCompletion.nonneg).mpr
      ⟨r, hr0, ?_⟩)
  rw [← (isLatticeHom_univEmbed e).map_abs, ← univEmbed_unit e, ← map_smul]
  exact (isLatticeHom_univEmbed e).monotone hr

/-- Every element in `LinearMap.range hT.extCondExp` belongs to `hT.lInftySpace`. -/
theorem ConditionalRieszTriple.range_extCondExp_mem_lInftySpace (hT : ConditionalRieszTriple E e T)
    {u : ↥hT.l1Space} (hu : u ∈ LinearMap.range hT.extCondExp) :
    u.val ∈ hT.lInftySpace := by
  refine (ConditionalRieszTriple.mem_lInftySpace_iff hT).mpr
    ⟨|u|, (ConditionalRieszTriple.conditionalRieszTriple_extCondExp hT).abs_mem_range hu, ?_⟩
  exact le_rfl

/-- `hT.extCondExp` maps `L^1(T)` (in particular `L^\infty(T)`) into `L^\infty(T)`. -/
theorem ConditionalRieszTriple.extCondExp_mem_lInftySpace (hT : ConditionalRieszTriple E e T)
    (f : ↥hT.l1Space) :
    (hT.extCondExp f).val ∈ hT.lInftySpace :=
  ConditionalRieszTriple.range_extCondExp_mem_lInftySpace hT ⟨f, rfl⟩

/-- For any `0 ≤ u` in `LinearMap.range hT.extCondExp` and `0 < p`, `univRpow e u.1 p` lies in
`hT.l1Cone` and is fixed by `hT.extCondExpPos`. -/
theorem ConditionalRieszTriple.range_extCondExp_univRpow_mem_l1Cone
    (hT : ConditionalRieszTriple E e T) {u : ↥hT.l1Space}
    (huR : u ∈ LinearMap.range hT.extCondExp) (hu0 : 0 ≤ u) {p : ℝ} (hp : 0 < p) :
    univRpow e u.val p ∈ hT.l1Cone ∧
        hT.extCondExpPos (univRpow e u.val p) = univRpow e u.val p := by
  let _ : IsWeakOrderUnit e := hT.isWeakOrderUnit
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e hT.nonneg_unit) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  have h1 : (0 : UniversalCompletion e hT.nonneg_unit) ≤ 1 :=
    instIsWeakOrderUnitOneUniversalCompletion.nonneg
  let hT1 := ConditionalRieszTriple.conditionalRieszTriple_extCondExp hT
  have hidealRpow_range : ∀ {z : E}, 0 ≤ z → z ∈ LinearMap.range T →
      z ∈ principalOrderIdeal e → idealRpow e z p ∈ LinearMap.range T := by
    intro z hz0 hzR hzI
    have hcomp_R : ∀ y ∈ LinearMap.range T, 0 ≤ y → compOf e y ∈ LinearMap.range T := by
      intro y hy hy0
      have hlub := isLUB_inf_nsmul_compOf hT.nonneg_unit hy0
      have hlub2 := isLUB_sup_of_bdd_li (Set.range_nonempty _)
        (⟨e, by rintro _ ⟨n, rfl⟩; exact inf_le_left⟩ :
          BddAbove (Set.range fun n : ℕ ↦ e ⊓ (n • y)))
      rw [hlub.unique hlub2]
      refine hT.latticeSup_mem_range (Set.range_nonempty _) ?_
        ⟨e, by rintro _ ⟨n, rfl⟩; exact inf_le_left⟩
      rintro _ ⟨n, rfl⟩
      exact hT.inf_mem_range hT.unit_mem_range
        ((LinearMap.range T).toAddSubmonoid.nsmul_mem hy n)
    have happrox_R : ∀ n : ℕ, idealRpowApprox e z p n ∈ LinearMap.range T := by
      intro n
      rw [idealRpowApprox_def]
      refine (LinearMap.range T).sum_mem fun k _ ↦ (LinearMap.range T).smul_mem _ ?_
      exact hcomp_R _ (hT.posPart_mem_range ((LinearMap.range T).sub_mem hzR
        ((LinearMap.range T).smul_mem _ hT.unit_mem_range))) (posPart_nonneg _)
    have hlub_rpow := isLUB_idealRpow hT.nonneg_unit hz0 hzI hp
    obtain ⟨rz, _, hrz⟩ := (mem_principalOrderIdeal_iff_of_nonneg hT.nonneg_unit).mp hzI
    rw [abs_of_nonneg hz0] at hrz
    have hbdd_rpow : BddAbove (Set.range (idealRpowApprox e z p)) :=
      ⟨(rz ^ p) • e, by
        rintro _ ⟨n, rfl⟩
        exact idealRpowApprox_le_rpow_smul hT.nonneg_unit (by positivity) hp hrz n⟩
    have hlub_sup := isLUB_sup_of_bdd_li (Set.range_nonempty _) hbdd_rpow
    rw [hlub_rpow.unique hlub_sup]
    refine hT.latticeSup_mem_range (Set.range_nonempty _) ?_ hbdd_rpow
    rintro _ ⟨n, rfl⟩; exact happrox_R n
  let un : ℕ → ↥hT.l1Space := fun n ↦ u ⊓ ((n : ℝ) • hT.l1Unit)
  have hun0 : ∀ n, 0 ≤ un n := fun n ↦ le_inf hu0 (smul_nonneg (Nat.cast_nonneg n) hT1.nonneg_unit)
  have hunR : ∀ n, un n ∈ LinearMap.range hT.extCondExp := fun n ↦
    hT1.inf_mem_range huR ((LinearMap.range hT.extCondExp).smul_mem _ hT1.unit_mem_range)
  have hun_mono : Monotone fun n ↦ (un n).val := fun _ _ hmn ↦
    inf_le_inf_left u.val (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr hmn) h1)
  have hun_lub : IsLUB (Set.range fun n ↦ (un n).val) u.val := by
    have hfun : (fun n : ℕ ↦ (un n).val) =
        fun n : ℕ ↦ u.val ⊓ ((n : ℝ) • (1 : UniversalCompletion e hT.nonneg_unit)) :=
      funext fun _ ↦ rfl
    rw [hfun]
    exact isLUB_inf_nsmul_unit_li instIsWeakOrderUnitOneUniversalCompletion
      (show (0 : UniversalCompletion e hT.nonneg_unit) ≤ u.val from hu0)
  have hun_rpow : ∀ n : ℕ,
      univRpow e (un n).val p ∈ hT.l1Cone ∧
        hT.extCondExpPos (univRpow e (un n).val p) = univRpow e (un n).val p := by
    intro n
    have hun_I : (un n).val ∈ principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) :=
      (mem_principalOrderIdeal_iff_of_nonneg h1).mpr ⟨(n : ℝ), Nat.cast_nonneg n, by
        rw [abs_of_nonneg (show (0 : UniversalCompletion e hT.nonneg_unit) ≤
            (un n).val from hun0 n)]
        exact inf_le_right⟩
    obtain ⟨xn, ⟨hxnI, hxn_eq⟩, _⟩ := principalOrderIdeal_one_eq_range e hun_I
    have hxn0 : 0 ≤ xn := inf_eq_left.mp (univEmbed_injective e (by
      have hun0' : (0 : UniversalCompletion e hT.nonneg_unit) ≤ (un n).val := hun0 n
      rw [(isLatticeHom_univEmbed e).map_inf, hxn_eq, map_zero, inf_eq_left.mpr hun0']))
    have hxn_emb : hT.l1Embed xn = un n := Subtype.ext (hxn_eq.trans rfl)
    have hxnR : xn ∈ LinearMap.range T := hT.mem_range_self.mpr (hT.l1Embed_injective (by
      rw [← ConditionalRieszTriple.extCondExp_l1Embed hT xn, hxn_emb,
        hT1.mem_range_self.mp (hunR n)]))
    have hpow_emb : univRpow e (un n).val p = univEmbed e (idealRpow e xn p) := by
      rw [← hxn_eq, univRpow_univEmbed hxn0 hxnI hp]
    have hpow0 := idealRpow_nonneg hT.nonneg_unit hxn0 hxnI hp
    have hpowR := hidealRpow_range hxn0 hxnR hxnI
    refine ⟨?_, ?_⟩
    · rw [hpow_emb]; exact ConditionalRieszTriple.univEmbed_mem_l1Cone hT hpow0
    · rw [hpow_emb, ConditionalRieszTriple.extCondExpPos_univEmbed hT hpow0,
        hT.mem_range_self.mp hpowR]
  have hdir_p : DirectedOn (· ≤ ·) (Set.range fun n ↦ univRpow e (un n).val p) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    refine ⟨univRpow e (un (max m n)).val p, ⟨max m n, rfl⟩,
      univRpow_mono hT.nonneg_unit (hun0 m) (hun_mono (le_max_left m n)) hp,
      univRpow_mono hT.nonneg_unit (hun0 n) (hun_mono (le_max_right m n)) hp⟩
  have hlub_p : IsLUB (Set.range fun n ↦ univRpow e (un n).val p) (univRpow e u.val p) :=
    univRpow_orderContinuous_below hT.nonneg_unit hp (fun n ↦ hun0 n) hun_lub
  have hbdd_Tp : BddAbove (Set.range fun n ↦ hT.extCondExpPos (univRpow e (un n).val p)) :=
    ⟨univRpow e u.val p, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [(hun_rpow n).2]
      exact hlub_p.1 ⟨n, rfl⟩⟩
  have hconv := ConditionalRieszTriple.extCondExpPos_orderContinuous_below hT
    hdir_p (fun n ↦ (hun_rpow n).1) hlub_p hbdd_Tp
  refine ⟨hconv.1, ?_⟩
  have hlub_Tp : IsLUB (Set.range fun n ↦ univRpow e (un n).val p)
      (hT.extCondExpPos (univRpow e u.val p)) := by
    convert hconv.2 using 1
    ext z; simp [(hun_rpow _).2]
  exact hlub_Tp.unique hlub_p

/-- Inclusion $L^\infty(T) \subseteq L^p(T)$ for all `1 ≤ p`. -/
theorem ConditionalRieszTriple.lInftySpace_le_lpSpace (hT : ConditionalRieszTriple E e T) {p : ℝ}
    (hp : 1 ≤ p) :
    hT.lInftySpace ≤ hT.lpSpace p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  intro f hf
  rw [ConditionalRieszTriple.mem_lpSpace_iff hT hp]
  obtain ⟨u, huR, hfu⟩ := (ConditionalRieszTriple.mem_lInftySpace_iff hT).mp hf
  have hu0 : 0 ≤ u := Subtype.mk_le_mk.mpr ((abs_nonneg f).trans hfu)
  have hu_rpow := (ConditionalRieszTriple.range_extCondExp_univRpow_mem_l1Cone hT huR hu0 hp0).1
  exact ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT
    (univRpow_nonneg hT.nonneg_unit (abs_nonneg f) hp0)
    (univRpow_mono hT.nonneg_unit (abs_nonneg f) hfu hp0)
    hu_rpow

end LInftySpaceDef

section LInftyNormTheory

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {T : E →ₗ[ℝ] E}

/-- The `E^u`-valued $L^\infty(T)$ norm
`‖f‖_{T, ∞} = inf {u.1 | u ∈ LinearMap.range hT.extCondExp ∧ |f| ≤ u.1}`
(Azouzi–Trabelsi 2017). -/
@[expose]
noncomputable def ConditionalRieszTriple.lInftyNorm (hT : ConditionalRieszTriple E e T)
    (f : UniversalCompletion e hT.nonneg_unit) : UniversalCompletion e hT.nonneg_unit :=
  latticeInf {w : UniversalCompletion e hT.nonneg_unit |
    (∃ u : ↥hT.l1Space, u ∈ LinearMap.range hT.extCondExp ∧ u.val = w) ∧ |f| ≤ w}

/-- Definitional unfolding of `ConditionalRieszTriple.lInftyNorm`. -/
lemma ConditionalRieszTriple.lInftyNorm_def (hT : ConditionalRieszTriple E e T)
    (f : UniversalCompletion e hT.nonneg_unit) :
    hT.lInftyNorm f =
      latticeInf {w : UniversalCompletion e hT.nonneg_unit |
        (∃ u : ↥hT.l1Space, u ∈ LinearMap.range hT.extCondExp ∧ u.val = w) ∧ |f| ≤ w} := rfl

private lemma lInftyDom_nonempty_bdd (hT : ConditionalRieszTriple E e T)
    {f : UniversalCompletion e hT.nonneg_unit} (hf : f ∈ hT.lInftySpace) :
    let S := {w : UniversalCompletion e hT.nonneg_unit |
      (∃ u : ↥hT.l1Space, u ∈ LinearMap.range hT.extCondExp ∧ u.val = w) ∧ |f| ≤ w}
    S.Nonempty ∧ BddBelow S := by
  obtain ⟨u, huR, hfu⟩ := (ConditionalRieszTriple.mem_lInftySpace_iff hT).mp hf
  exact ⟨⟨u.val, ⟨u, huR, rfl⟩, hfu⟩, ⟨0, fun _ hw ↦ (abs_nonneg f).trans hw.2⟩⟩

/-- `hT.lInftyNorm f` is the greatest lower bound of
`{w | (∃ u ∈ LinearMap.range hT.extCondExp, u.1 = w) ∧ |f| ≤ w}`. -/
theorem ConditionalRieszTriple.isGLB_lInftyNorm (hT : ConditionalRieszTriple E e T)
    {f : UniversalCompletion e hT.nonneg_unit} (hf : f ∈ hT.lInftySpace) :
    IsGLB {w : UniversalCompletion e hT.nonneg_unit |
      (∃ u : ↥hT.l1Space, u ∈ LinearMap.range hT.extCondExp ∧ u.val = w) ∧ |f| ≤ w}
      (hT.lInftyNorm f) :=
  isGLB_inf_of_bdd_li (lInftyDom_nonempty_bdd hT hf).1 (lInftyDom_nonempty_bdd hT hf).2

/-- Nonnegativity of `hT.lInftyNorm f` for `f ∈ hT.lInftySpace`. -/
theorem ConditionalRieszTriple.lInftyNorm_nonneg (hT : ConditionalRieszTriple E e T)
    {f : UniversalCompletion e hT.nonneg_unit} (hf : f ∈ hT.lInftySpace) :
    0 ≤ hT.lInftyNorm f :=
  (ConditionalRieszTriple.isGLB_lInftyNorm hT hf).2 fun _ hw ↦ (abs_nonneg f).trans hw.2

/-- For every `f ∈ hT.lInftySpace`, `|f| ≤ hT.lInftyNorm f`. -/
theorem ConditionalRieszTriple.abs_le_lInftyNorm (hT : ConditionalRieszTriple E e T)
    {f : UniversalCompletion e hT.nonneg_unit} (hf : f ∈ hT.lInftySpace) :
    |f| ≤ hT.lInftyNorm f :=
  (ConditionalRieszTriple.isGLB_lInftyNorm hT hf).2 fun _ hw ↦ hw.2

/-- Upper bound `hT.lInftyNorm f ≤ u.1` whenever `u ∈ LinearMap.range hT.extCondExp` and
`|f| ≤ u.1`. -/
theorem ConditionalRieszTriple.lInftyNorm_le_of_abs_le_mem_range (hT : ConditionalRieszTriple E e T)
    {f : UniversalCompletion e hT.nonneg_unit} {u : ↥hT.l1Space}
    (huR : u ∈ LinearMap.range hT.extCondExp) (hfu : |f| ≤ u.val) :
    hT.lInftyNorm f ≤ u.val := by
  have hf : f ∈ hT.lInftySpace :=
    (ConditionalRieszTriple.mem_lInftySpace_iff hT).mpr ⟨u, huR, hfu⟩
  exact (ConditionalRieszTriple.isGLB_lInftyNorm hT hf).1 ⟨⟨u, huR, rfl⟩, hfu⟩

/-- Upper bound `hT.lInftyNorm f ≤ c • 1` whenever `0 ≤ c` and `|f| ≤ c • 1`. -/
theorem ConditionalRieszTriple.lInftyNorm_le_of_abs_le_smul (hT : ConditionalRieszTriple E e T)
    {f : UniversalCompletion e hT.nonneg_unit} {c : ℝ} (_hc : 0 ≤ c)
    (hfc : |f| ≤ c • (1 : UniversalCompletion e hT.nonneg_unit)) :
    hT.lInftyNorm f ≤ c • (1 : UniversalCompletion e hT.nonneg_unit) :=
  ConditionalRieszTriple.lInftyNorm_le_of_abs_le_mem_range hT
    ((LinearMap.range hT.extCondExp).smul_mem c
      (ConditionalRieszTriple.conditionalRieszTriple_extCondExp hT).unit_mem_range)
    (by change |f| ≤ c • (1 : UniversalCompletion e hT.nonneg_unit); exact hfc)

/-- For every `f ∈ hT.lInftySpace`, `hT.lInftyNorm f` is attained as `u.1` for some
nonnegative `u ∈ LinearMap.range hT.extCondExp`. -/
theorem ConditionalRieszTriple.lInftyNorm_mem_range_extCondExp
    (hT : ConditionalRieszTriple E e T) {f : UniversalCompletion e hT.nonneg_unit}
    (hf : f ∈ hT.lInftySpace) :
    ∃ u : ↥hT.l1Space, 0 ≤ u ∧ u ∈ LinearMap.range hT.extCondExp ∧ u.val = hT.lInftyNorm f := by
  let hT1 := ConditionalRieszTriple.conditionalRieszTriple_extCondExp hT
  let _ : IsVectorSublattice (LinearMap.range hT.extCondExp) := hT1.isVectorSublattice_range
  let _ : IsDedekindComplete ↥(LinearMap.range hT.extCondExp) := hT1.isDedekindComplete_range
  obtain ⟨u₀, hu₀R, hfu₀⟩ := (ConditionalRieszTriple.mem_lInftySpace_iff hT).mp hf
  let SR : Set ↥(LinearMap.range hT.extCondExp) :=
    {u : ↥(LinearMap.range hT.extCondExp) | |f| ≤ (u : ↥hT.l1Space).val}
  have hneR : SR.Nonempty := ⟨⟨u₀, hu₀R⟩, hfu₀⟩
  have hbddR : BddBelow SR := ⟨0, fun _ hu ↦ (abs_nonneg f).trans hu⟩
  have hglbR := isGLB_inf_of_bdd_li hneR hbddR
  set uR := latticeInf SR
  have hglb_L1 : IsGLB (Subtype.val '' SR) (uR : ↥hT.l1Space) :=
    hT1.isRegularSublattice_range.isGLB hneR hglbR
  have hne_L1 : (Subtype.val '' SR).Nonempty := hneR.image Subtype.val
  have hglb_Eu : IsGLB (Subtype.val '' (Subtype.val '' SR)) (uR : ↥hT.l1Space).val :=
    (ConditionalRieszTriple.isRegularSublattice_l1Space hT).isGLB hne_L1 hglb_L1
  have hset_eq : Subtype.val '' (Subtype.val '' SR) =
      {w : UniversalCompletion e hT.nonneg_unit |
        (∃ u : ↥hT.l1Space, u ∈ LinearMap.range hT.extCondExp ∧ u.val = w) ∧ |f| ≤ w} := by
    ext w
    constructor
    · rintro ⟨_, ⟨⟨u, huR⟩, hfu, rfl⟩, rfl⟩
      exact ⟨⟨u, huR, rfl⟩, hfu⟩
    · rintro ⟨⟨u, huR, rfl⟩, hfu⟩
      exact ⟨u, ⟨⟨u, huR⟩, hfu, rfl⟩, rfl⟩
  have hglb_dom : IsGLB {w : UniversalCompletion e hT.nonneg_unit |
      (∃ u : ↥hT.l1Space, u ∈ LinearMap.range hT.extCondExp ∧ u.val = w) ∧ |f| ≤ w}
      (uR : ↥hT.l1Space).val :=
    hset_eq ▸ hglb_Eu
  have huR_eq : (uR : ↥hT.l1Space).val = hT.lInftyNorm f :=
    hglb_dom.unique (ConditionalRieszTriple.isGLB_lInftyNorm hT hf)
  have huR0 : 0 ≤ (uR : ↥hT.l1Space) := Subtype.mk_le_mk.mpr
    (huR_eq ▸ ConditionalRieszTriple.lInftyNorm_nonneg hT hf)
  exact ⟨uR.val, huR0, uR.property, huR_eq⟩

end LInftyNormTheory

section AveragingAndHolder

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E] [IsDedekindComplete E] {e : E} {T : E →ₗ[ℝ] E}

private lemma extCondExpPos_mul_of_mem_range_bounded (hT : ConditionalRieszTriple E e T)
    {u : ↥hT.l1Space} (huR : u ∈ LinearMap.range hT.extCondExp) (hu0 : 0 ≤ u)
    (huI : u.val ∈ principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit))
    {g : UniversalCompletion e hT.nonneg_unit} (hg : g ∈ hT.l1Cone) :
    u.val * g ∈ hT.l1Cone ∧ hT.extCondExpPos (u.val * g) = u.val * hT.extCondExpPos g := by
  let _ : IsWeakOrderUnit e := hT.isWeakOrderUnit
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e hT.nonneg_unit) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  have h1 : (0 : UniversalCompletion e hT.nonneg_unit) ≤ 1 :=
    instIsWeakOrderUnitOneUniversalCompletion.nonneg
  have hu0' : (0 : UniversalCompletion e hT.nonneg_unit) ≤ u.val := hu0
  obtain ⟨r, hr0, hr⟩ := (mem_principalOrderIdeal_iff_of_nonneg h1).mp huI
  rw [abs_of_nonneg hu0'] at hr
  have hug_mem : u.val * g ∈ hT.l1Cone :=
    ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT (IsFAlgebra.mul_nonneg hu0' hg.1)
      ((mul_mono_right hr hg.1).trans_eq (by rw [smul_mul_assoc, one_mul]))
      ((ConditionalRieszTriple.extCondExpPos_smul hT hr0 hg).1)
  refine ⟨hug_mem, ?_⟩
  obtain ⟨z, ⟨hzI, hzu⟩, _⟩ := principalOrderIdeal_one_eq_range e huI
  have hz0 : 0 ≤ z := inf_eq_left.mp (univEmbed_injective e
    (by rw [(isLatticeHom_univEmbed e).map_inf, hzu, map_zero, inf_eq_left.mpr hu0']))
  have hz_emb : hT.l1Embed z = u := Subtype.ext (hzu.trans rfl)
  have hzR : z ∈ LinearMap.range T := hT.mem_range_self.mpr (hT.l1Embed_injective (by
    rw [← ConditionalRieszTriple.extCondExp_l1Embed hT z, hz_emb,
      (ConditionalRieszTriple.conditionalRieszTriple_extCondExp hT).mem_range_self.mp huR]))
  let gn : ℕ → UniversalCompletion e hT.nonneg_unit := fun n ↦ g ⊓ ((n : ℝ) • 1)
  have hgn0 : ∀ n, 0 ≤ gn n := fun n ↦ le_inf hg.1 (smul_nonneg (Nat.cast_nonneg n) h1)
  have hgn_mono : Monotone gn := fun _ _ hmn ↦
    inf_le_inf_left g (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr hmn) h1)
  have hdir_g : DirectedOn (· ≤ ·) (Set.range gn) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨gn (max m n), ⟨max m n, rfl⟩, hgn_mono (le_max_left m n), hgn_mono (le_max_right m n)⟩
  have hgn_cone : ∀ n, gn n ∈ hT.l1Cone := fun n ↦
    ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT (hgn0 n) inf_le_left hg
  have hlub_g : IsLUB (Set.range gn) g :=
    isLUB_inf_nsmul_unit_li instIsWeakOrderUnitOneUniversalCompletion hg.1
  have hconv_g := (ConditionalRieszTriple.extCondExpPos_orderContinuous_below hT hdir_g
    hgn_cone hlub_g ⟨hT.extCondExpPos g, by
      rintro _ ⟨n, rfl⟩
      exact ConditionalRieszTriple.extCondExpPos_mono hT (hgn0 n) inf_le_left hg⟩).2
  have hlub_ug : IsLUB (Set.range fun n ↦ u.val * gn n) (u.val * g) :=
      isLUB_mul_left_univ hu0' hlub_g
  have hdir_ug : DirectedOn (· ≤ ·) (Set.range fun n ↦ u.val * gn n) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨u.val * gn (max m n), ⟨max m n, rfl⟩,
      mul_mono_left hu0' (hgn_mono (le_max_left m n)),
      mul_mono_left hu0' (hgn_mono (le_max_right m n))⟩
  have hugn_cone : ∀ n, u.val * gn n ∈ hT.l1Cone := fun n ↦
    ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT (IsFAlgebra.mul_nonneg hu0' (hgn0 n))
      (mul_mono_left hu0' inf_le_left) hug_mem
  have hconv_ug := (ConditionalRieszTriple.extCondExpPos_orderContinuous_below hT hdir_ug
    hugn_cone hlub_ug ⟨hT.extCondExpPos (u.val * g), by
      rintro _ ⟨n, rfl⟩
      exact ConditionalRieszTriple.extCondExpPos_mono hT (IsFAlgebra.mul_nonneg hu0' (hgn0 n))
        (mul_mono_left hu0' inf_le_left) hug_mem⟩).2
  have htrunc_eq : ∀ n : ℕ, hT.extCondExpPos (u.val * gn n) = u.val * hT.extCondExpPos (gn n) := by
    intro n
    have hgnI : gn n ∈ principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) :=
      (isOrderIdeal_principalOrderIdeal _).mem_of_nonneg_of_le (hgn0 n) inf_le_right
        ((principalOrderIdeal _).smul_mem _ (mem_principalOrderIdeal_self _))
    obtain ⟨xn, ⟨hxnI, hxn_eq⟩, _⟩ := principalOrderIdeal_one_eq_range e hgnI
    have hxn0 : 0 ≤ xn := inf_eq_left.mp (univEmbed_injective e
      (by rw [(isLatticeHom_univEmbed e).map_inf, hxn_eq, map_zero, inf_eq_left.mpr (hgn0 n)]))
    have hTxnI : T xn ∈ principalOrderIdeal e := by
      obtain ⟨rx, _, hrx⟩ := (mem_principalOrderIdeal_iff_of_nonneg hT.nonneg_unit).mp hxnI
      rw [abs_of_nonneg hxn0] at hrx
      refine (isOrderIdeal_principalOrderIdeal e).mem_of_nonneg_of_le
        (hT.isStrictlyPositive.map_nonneg hxn0) ?_
        ((principalOrderIdeal e).smul_mem rx (mem_principalOrderIdeal_self e))
      calc T xn ≤ T (rx • e) :=
            LinearMap.IsStrictlyPositive.monotone hT.isStrictlyPositive hrx
        _ = rx • e := by rw [map_smul, hT.map_unit]
    have hprod_eq : u.val * gn n = univEmbed e (idealPosMul e z xn) := by
      rw [← hzu, ← hxn_eq, univEmbed_idealPosMul e hz0 hxn0 hzI hxnI]
    rw [hprod_eq, ← hxn_eq,
      ConditionalRieszTriple.extCondExpPos_univEmbed hT
        (idealPosMul_nonneg hT.nonneg_unit hzI hxn0),
      ConditionalRieszTriple.extCondExpPos_univEmbed hT hxn0,
      hT.averaging_posMul hzR hz0 hzI hxn0 hxnI,
      univEmbed_idealPosMul e hz0 (hT.isStrictlyPositive.map_nonneg hxn0) hzI hTxnI, hzu]
  have hlub_rhs : IsLUB (Set.range fun n ↦ u.val * hT.extCondExpPos (gn n))
      (u.val * hT.extCondExpPos g) :=
    isLUB_mul_left_univ hu0' hconv_g
  have hlub_lhs : IsLUB (Set.range fun n ↦ u.val * hT.extCondExpPos (gn n))
      (hT.extCondExpPos (u.val * g)) := by
    convert hconv_ug using 1; ext w; simp [htrunc_eq]
  exact hlub_lhs.unique hlub_rhs

/-- Pull-out averaging on the positive cone: for `0 ≤ u` in `LinearMap.range hT.extCondExp` and
`g ∈ hT.l1Cone`, `u.1 * g ∈ hT.l1Cone` and `hT.extCondExpPos (u.1 * g) = u.1 * hT.extCondExpPos g`.
-/
theorem ConditionalRieszTriple.extCondExpPos_mul_of_mem_range_extCondExp
    (hT : ConditionalRieszTriple E e T) {u : ↥hT.l1Space}
    (huR : u ∈ LinearMap.range hT.extCondExp) (hu0 : 0 ≤ u)
    {g : UniversalCompletion e hT.nonneg_unit} (hg : g ∈ hT.l1Cone) :
    u.val * g ∈ hT.l1Cone ∧ hT.extCondExpPos (u.val * g) = u.val * hT.extCondExpPos g := by
  let _ : IsArchimedeanLatticeGroup (UniversalCompletion e hT.nonneg_unit) :=
    IsDedekindComplete.isArchimedeanLatticeGroup inferInstance
  have h1 : (0 : UniversalCompletion e hT.nonneg_unit) ≤ 1 :=
    instIsWeakOrderUnitOneUniversalCompletion.nonneg
  let hT1 := ConditionalRieszTriple.conditionalRieszTriple_extCondExp hT
  have hu0' : (0 : UniversalCompletion e hT.nonneg_unit) ≤ u.val := hu0
  let um : ℕ → ↥hT.l1Space := fun m ↦ u ⊓ ((m : ℝ) • hT.l1Unit)
  have hum0 : ∀ m, 0 ≤ um m := fun m ↦ le_inf hu0 (smul_nonneg (Nat.cast_nonneg m) hT1.nonneg_unit)
  have humR : ∀ m, um m ∈ LinearMap.range hT.extCondExp := fun m ↦
    hT1.inf_mem_range huR ((LinearMap.range hT.extCondExp).smul_mem _ hT1.unit_mem_range)
  have humI : ∀ m,
      (um m).val ∈ principalOrderIdeal (1 : UniversalCompletion e hT.nonneg_unit) := fun m ↦
    (mem_principalOrderIdeal_iff_of_nonneg h1).mpr ⟨(m : ℝ), Nat.cast_nonneg m, by
      rw [abs_of_nonneg (show (0 : UniversalCompletion e hT.nonneg_unit) ≤ (um m).val from hum0 m)]
      exact inf_le_right⟩
  have hum_mono : Monotone fun m ↦ (um m).val := fun _ _ hmn ↦
    inf_le_inf_left u.val (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr hmn) h1)
  have hlub_u : IsLUB (Set.range fun m ↦ (um m).val) u.val := by
    have hfun : (fun m : ℕ ↦ (um m).val) =
        fun m : ℕ ↦ u.val ⊓ ((m : ℝ) • (1 : UniversalCompletion e hT.nonneg_unit)) :=
      funext fun _ ↦ rfl
    rw [hfun]
    exact isLUB_inf_nsmul_unit_li instIsWeakOrderUnitOneUniversalCompletion hu0'
  have hlub_ug : IsLUB (Set.range fun m ↦ (um m).val * g) (u.val * g) :=
    isLUB_mul_right_univ hg.1 hlub_u
  have hdir_ug : DirectedOn (· ≤ ·) (Set.range fun m ↦ (um m).val * g) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨(um (max m n)).val * g, ⟨max m n, rfl⟩,
      mul_mono_right (hum_mono (le_max_left m n)) hg.1,
      mul_mono_right (hum_mono (le_max_right m n)) hg.1⟩
  have hstep : ∀ m : ℕ,
      (um m).val * g ∈ hT.l1Cone ∧
          hT.extCondExpPos ((um m).val * g) = (um m).val * hT.extCondExpPos g :=
    fun m ↦ extCondExpPos_mul_of_mem_range_bounded hT (humR m) (hum0 m) (humI m) hg
  have hbdd_Tug : BddAbove (Set.range fun m ↦ hT.extCondExpPos ((um m).val * g)) :=
    ⟨u.val * hT.extCondExpPos g, by
      rintro _ ⟨m, rfl⟩
      dsimp only
      rw [(hstep m).2]
      exact mul_mono_right (hlub_u.1 ⟨m, rfl⟩) (ConditionalRieszTriple.extCondExpPos_nonneg hT hg)⟩
  have hconv := ConditionalRieszTriple.extCondExpPos_orderContinuous_below hT hdir_ug
    (fun m ↦ (hstep m).1) hlub_ug hbdd_Tug
  refine ⟨hconv.1, ?_⟩
  have hlub_rhs : IsLUB (Set.range fun m ↦ (um m).val * hT.extCondExpPos g)
      (u.val * hT.extCondExpPos g) :=
    isLUB_mul_right_univ (ConditionalRieszTriple.extCondExpPos_nonneg hT hg) hlub_u
  have hlub_lhs : IsLUB (Set.range fun m ↦ (um m).val * hT.extCondExpPos g)
      (hT.extCondExpPos (u.val * g)) := by
    convert hconv.2 using 1; ext w; simp [(hstep _).2]
  exact hlub_lhs.unique hlub_rhs

/-- Product membership: for `u ∈ LinearMap.range hT.extCondExp` and `g ∈ hT.l1Space`,
`u.1 * g ∈ hT.l1Space`. -/
theorem ConditionalRieszTriple.mul_mem_l1Space_of_mem_range_extCondExp
    (hT : ConditionalRieszTriple E e T) {u : ↥hT.l1Space}
    (huR : u ∈ LinearMap.range hT.extCondExp) {g : UniversalCompletion e hT.nonneg_unit}
    (hg : g ∈ hT.l1Space) :
    u.val * g ∈ hT.l1Space := by
  let hT1 := ConditionalRieszTriple.conditionalRieszTriple_extCondExp hT
  have habs_R : |u| ∈ LinearMap.range hT.extCondExp := hT1.abs_mem_range huR
  have hug_cone := (ConditionalRieszTriple.extCondExpPos_mul_of_mem_range_extCondExp hT
    habs_R (abs_nonneg u) hg).1
  rw [ConditionalRieszTriple.mem_l1Space_iff, abs_mul]
  exact hug_cone

/-- Full pull-out averaging property on $L^1(T)$: for `u ∈ LinearMap.range hT.extCondExp` and
`g : ↥hT.l1Space`, `(hT.extCondExp ⟨u.1 * g.1, huh⟩).1 = u.1 * (hT.extCondExp g).1`. -/
theorem ConditionalRieszTriple.extCondExp_mul_of_mem_range_extCondExp
    (hT : ConditionalRieszTriple E e T) {u : ↥hT.l1Space}
    (huR : u ∈ LinearMap.range hT.extCondExp) (g : ↥hT.l1Space) :
    ∃ hug : u.val * g.val ∈ hT.l1Space,
      (hT.extCondExp ⟨u.val * g.val, hug⟩).val = u.val * (hT.extCondExp g).val := by
  have hug := ConditionalRieszTriple.mul_mem_l1Space_of_mem_range_extCondExp hT huR g.property
  refine ⟨hug, ?_⟩
  let hT1 := ConditionalRieszTriple.conditionalRieszTriple_extCondExp hT
  have hup_R : u⁺ ∈ LinearMap.range hT.extCondExp := hT1.posPart_mem_range huR
  have hum_R : u⁻ ∈ LinearMap.range hT.extCondExp := hT1.negPart_mem_range huR
  have hgp_c : g.val⁺ ∈ hT.l1Cone := ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT
    (posPart_nonneg g.val) (sup_le (le_abs_self g.val) (abs_nonneg g.val)) g.property
  have hgm_c : g.val⁻ ∈ hT.l1Cone := ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT
    (negPart_nonneg g.val) (sup_le (neg_le_abs g.val) (abs_nonneg g.val)) g.property
  have hpp := ConditionalRieszTriple.extCondExpPos_mul_of_mem_range_extCondExp hT
    hup_R (posPart_nonneg u) hgp_c
  have hpm := ConditionalRieszTriple.extCondExpPos_mul_of_mem_range_extCondExp hT
    hup_R (posPart_nonneg u) hgm_c
  have hmp := ConditionalRieszTriple.extCondExpPos_mul_of_mem_range_extCondExp hT
    hum_R (negPart_nonneg u) hgp_c
  have hmm := ConditionalRieszTriple.extCondExpPos_mul_of_mem_range_extCondExp hT
    hum_R (negPart_nonneg u) hgm_c
  have hup0 : (0 : UniversalCompletion e hT.nonneg_unit) ≤ (u⁺).val := posPart_nonneg u
  have hum0 : (0 : UniversalCompletion e hT.nonneg_unit) ≤ (u⁻).val := negPart_nonneg u
  let a : ↥hT.l1Space := ⟨(u⁺).val * g.val⁺, by
    rw [ConditionalRieszTriple.mem_l1Space_iff,
      abs_of_nonneg (IsFAlgebra.mul_nonneg hup0 (posPart_nonneg g.val))]; exact hpp.1⟩
  let b : ↥hT.l1Space := ⟨(u⁻).val * g.val⁻, by
    rw [ConditionalRieszTriple.mem_l1Space_iff,
      abs_of_nonneg (IsFAlgebra.mul_nonneg hum0 (negPart_nonneg g.val))]; exact hmm.1⟩
  let c : ↥hT.l1Space := ⟨(u⁺).val * g.val⁻, by
    rw [ConditionalRieszTriple.mem_l1Space_iff,
      abs_of_nonneg (IsFAlgebra.mul_nonneg hup0 (negPart_nonneg g.val))]; exact hpm.1⟩
  let d : ↥hT.l1Space := ⟨(u⁻).val * g.val⁺, by
    rw [ConditionalRieszTriple.mem_l1Space_iff,
      abs_of_nonneg (IsFAlgebra.mul_nonneg hum0 (posPart_nonneg g.val))]; exact hmp.1⟩
  have hdecomp : (⟨u.val * g.val, hug⟩ : ↥hT.l1Space) = (a + b) - (c + d) := by
    apply Subtype.ext
    change u.val * g.val = (u.val⁺ * g.val⁺ + u.val⁻ * g.val⁻) - (u.val⁺ * g.val⁻ + u.val⁻ * g.val⁺)
    conv_lhs => rw [← posPart_sub_negPart u.val, ← posPart_sub_negPart g.val]
    ring
  rw [hdecomp, map_sub, map_add, map_add]
  change (hT.extCondExp a).val + (hT.extCondExp b).val - ((hT.extCondExp c).val +
      (hT.extCondExp d).val) =
    u.val * (hT.extCondExp g).val
  rw [ConditionalRieszTriple.extCondExp_of_nonneg hT
      (show 0 ≤ a from IsFAlgebra.mul_nonneg hup0 (posPart_nonneg g.val)),
    ConditionalRieszTriple.extCondExp_of_nonneg hT
      (show 0 ≤ b from IsFAlgebra.mul_nonneg hum0 (negPart_nonneg g.val)),
    ConditionalRieszTriple.extCondExp_of_nonneg hT
      (show 0 ≤ c from IsFAlgebra.mul_nonneg hup0 (negPart_nonneg g.val)),
    ConditionalRieszTriple.extCondExp_of_nonneg hT
      (show 0 ≤ d from IsFAlgebra.mul_nonneg hum0 (posPart_nonneg g.val))]
  dsimp only [a, b, c, d]
  rw [hpp.2, hmm.2, hpm.2, hmp.2]
  have hu_split : u.val = (u⁺).val - (u⁻).val := (posPart_sub_negPart u.val).symm
  have hTg_eq : (hT.extCondExp g).val = hT.extCondExpPos g.val⁺ - hT.extCondExpPos g.val⁻ := rfl
  rw [hu_split, hTg_eq]
  ring

/-- **$L^\infty(T)$–$L^1(T)$ Hölder inequality** (Azouzi–Trabelsi 2017, Theorem 3.7):
for `f ∈ hT.lInftySpace` and `g ∈ hT.l1Space`, `f * g ∈ hT.l1Space` and
`|(hT.extCondExp ⟨f * g, hfg⟩).1| ≤ hT.lInftyNorm f * hT.lpNorm 1 g`. -/
theorem ConditionalRieszTriple.holder_lInfty_l1 (hT : ConditionalRieszTriple E e T)
    {f g : UniversalCompletion e hT.nonneg_unit} (hf : f ∈ hT.lInftySpace)
    (hg : g ∈ hT.l1Space) :
    ∃ hfg : f * g ∈ hT.l1Space,
      |(hT.extCondExp ⟨f * g, hfg⟩).val| ≤ hT.lInftyNorm f * hT.lpNorm 1 g := by
  set w := hT.lInftyNorm f
  have hw0 : 0 ≤ w := ConditionalRieszTriple.lInftyNorm_nonneg hT hf
  have hfw : |f| ≤ w := ConditionalRieszTriple.abs_le_lInftyNorm hT hf
  obtain ⟨u, hu0, huR, hu_eq⟩ := ConditionalRieszTriple.lInftyNorm_mem_range_extCondExp hT hf
  have hwg := ConditionalRieszTriple.extCondExpPos_mul_of_mem_range_extCondExp hT huR hu0 hg
  rw [hu_eq] at hwg
  have hfg : f * g ∈ hT.l1Space := by
    rw [ConditionalRieszTriple.mem_l1Space_iff, abs_mul]
    exact ConditionalRieszTriple.mem_l1Cone_of_nonneg_of_le hT
      (IsFAlgebra.mul_nonneg (abs_nonneg f) (abs_nonneg g)) (mul_mono_right hfw (abs_nonneg g))
      hwg.1
  refine ⟨hfg, ?_⟩
  have hwg_l1 : w * |g| ∈ hT.l1Space := by
    rw [ConditionalRieszTriple.mem_l1Space_iff,
      abs_of_nonneg (IsFAlgebra.mul_nonneg hw0 (abs_nonneg g))]
    exact hwg.1
  have h_abs_le : (|⟨f * g, hfg⟩| : ↥hT.l1Space) ≤ ⟨w * |g|, hwg_l1⟩ := by
    change |f * g| ≤ w * |g|
    rw [abs_mul]
    exact mul_mono_right hfw (abs_nonneg g)
  have hT_abs :=
    LinearMap.IsStrictlyPositive.monotone
      (ConditionalRieszTriple.conditionalRieszTriple_extCondExp hT).isStrictlyPositive
      h_abs_le
  have h_tri : |(hT.extCondExp ⟨f * g, hfg⟩).val| ≤ (hT.extCondExp |⟨f * g, hfg⟩|).val := by
    refine abs_le'.mpr ⟨
      LinearMap.IsStrictlyPositive.monotone
        (ConditionalRieszTriple.conditionalRieszTriple_extCondExp hT).isStrictlyPositive
        (le_abs_self _), ?_⟩
    have hneg :=
      LinearMap.IsStrictlyPositive.monotone
        (ConditionalRieszTriple.conditionalRieszTriple_extCondExp hT).isStrictlyPositive
        (neg_le_abs (⟨f * g, hfg⟩ : ↥hT.l1Space))
    rwa [map_neg] at hneg
  have h_rhs : (hT.extCondExp ⟨w * |g|, hwg_l1⟩).val = w * hT.lpNorm 1 g := by
    rw [ConditionalRieszTriple.extCondExp_of_nonneg hT
        (show 0 ≤ (⟨w * |g|, hwg_l1⟩ : ↥hT.l1Space) from IsFAlgebra.mul_nonneg hw0 (abs_nonneg g)),
      hwg.2, ConditionalRieszTriple.lpNorm_def, one_div_one,
      univRpow_one hT.nonneg_unit (abs_nonneg g),
      univRpow_one hT.nonneg_unit (ConditionalRieszTriple.extCondExpPos_nonneg hT hg)]
  exact h_tri.trans ((Subtype.mk_le_mk.mp hT_abs).trans_eq h_rhs)

end AveragingAndHolder

end VectorLattice
