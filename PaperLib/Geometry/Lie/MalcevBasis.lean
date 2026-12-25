module

public import PaperLib.Geometry.Lie.NilpotentLattice
public import PaperLib.Geometry.Lie.Nilmanifold

/-!
# Filtration-Adapted Mal'cev Bases for Uniform Lattices

This module proves the existence of a filtration-adapted Mal'cev basis `X` of the Lie algebra `𝔤`
for any uniform lattice `N ≤ G` in a connected, simply connected, nilpotent, Hausdorff,
second-countable smooth real Lie group `G` modeled on `EuclideanSpace ℝ (Fin d)`, such that every
lower central ideal `γ_i(𝔤)` is a tail span of `X` and `N = malcevCoordInv X '' ℤ^d`
(1-to-1).

## Main results

- `PaperLib.LieGroup.exists_adaptedBasis_of_isUniformLattice`: existence of a filtration-adapted
  Mal'cev basis `X` of `𝔤` with `N = malcevCoordInv X '' ℤ^d`.

## References

- A. I. Mal'cev, *On a class of homogeneous spaces*, Izv. Akad. Nauk SSSR Ser. Mat. **13**
  (1949), 9--32, Theorem 4.
- M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Springer, 1972, Theorem 2.12.
- L. J. Corwin and F. P. Greenleaf, *Representations of Nilpotent Lie Groups and Their
  Applications*, Cambridge University Press, 1990, Theorem 5.1.8.
* Charlotte Deconinck, Karel Dekimpe, *Nielsen numbers of affine n-valued maps on nilmanifolds*,
  arXiv:2304.04438 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Manifold Set TopologicalSpace Topology
open scoped ContDiff Manifold Pointwise commutatorElement

namespace PaperLib

namespace LieGroup

section MalcevBasis

private lemma isDiscrete_of_discreteTopology {X : Type*} [TopologicalSpace X] {s : Set X}
    [DiscreteTopology s] : IsDiscrete s :=
  isDiscrete_iff_discreteTopology.mpr inferInstance

private lemma bchBracketCoeff_mem_comm_lieIdeal {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (I : LieIdeal ℝ L) {H : ℕ → L} (k r : ℕ) (hk : 1 ≤ k)
    (hH : ∀ j, 1 ≤ j → j ≤ r → H j ∈ I) :
    _root_.LieAlgebra.bchBracketCoeff H k r ∈ ⁅(⊤ : LieIdeal ℝ L), I⁆ := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    rw [_root_.LieAlgebra.bchBracketCoeff_succ]
    refine sum_mem fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [_root_.LieAlgebra.bchBracketCoeff_zero]
      exact LieSubmodule.lie_mem_lie trivial (I.smul_mem _ (hH (r - j + 1) (by omega) (by omega)))
    · exact (⁅(⊤ : LieIdeal ℝ L), I⁆).lie_mem
        (ih (r - j) hk_pos fun m hm1 hm2 ↦ hH m hm1 (by omega))

private lemma bchTerm_mem_comm_lieIdeal {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (I : LieIdeal ℝ L) {u v : L} (hu : u ∈ I) (hv : v ∈ I) :
    ∀ n : ℕ, 2 ≤ n → _root_.LieAlgebra.bchTerm n u v ∈ ⁅(⊤ : LieIdeal ℝ L), I⁆ := by
  have hle_I : ⁅(⊤ : LieIdeal ℝ L), I⁆ ≤ I := by
    rw [← LieSubmodule.toSubmodule_le_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span']
    exact Submodule.span_le.mpr fun _ ⟨_, _, _, hy, heq⟩ ↦ heq ▸ I.lie_mem hy
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases n with _ | _ | m
    · omega
    · omega
    · rw [_root_.LieAlgebra.bchTerm_succ_succ]
      refine ⁅(⊤ : LieIdeal ℝ L), I⁆.smul_mem _ (sub_mem (⁅(⊤ : LieIdeal ℝ L), I⁆.smul_mem _ ?_)
        (sum_mem fun j hj ↦ ⁅(⊤ : LieIdeal ℝ L), I⁆.smul_mem _ ?_))
      · have had_mem : ∀ k : ℕ, 1 ≤ k →
            ((_root_.LieAlgebra.ad ℝ L v) ^ k) u ∈ ⁅(⊤ : LieIdeal ℝ L), I⁆ := fun k hk ↦ by
          induction k with
          | zero => omega
          | succ k ihk =>
            rcases Nat.eq_zero_or_pos k with rfl | hk_pos
            · simpa [_root_.LieAlgebra.ad_apply] using LieSubmodule.lie_mem_lie trivial hu
            · rw [pow_succ', mul_apply_eq_comp, _root_.LieAlgebra.ad_apply]
              exact ⁅(⊤ : LieIdeal ℝ L), I⁆.lie_mem (ihk hk_pos)
        exact had_mem (m + 1) (by omega)
      · exact bchBracketCoeff_mem_comm_lieIdeal I j (m + 1) (Finset.mem_Icc.mp hj).1
          fun k hk1 hk2 ↦ by
            rcases eq_or_lt_of_le hk1 with rfl | hk2'
            · simpa [_root_.LieAlgebra.bchTerm_one] using add_mem hu hv
            · exact hle_I (ih k (by omega) hk2')

private lemma log_mul_eq_bch {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] [Group.IsNilpotent G]
    {log : G → LeftInvariantDerivation (𝓡 d) G}
    (hleft : Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)))
    (hright : Function.RightInverse log (lieExp (I := 𝓡 d) (G := G)))
    (g₁ g₂ : G) :
    log (g₁ * g₂) = _root_.LieAlgebra.bch (log g₁) (log g₂) := by
  let _ : LieModule.IsNilpotent (LeftInvariantDerivation (𝓡 d) G)
      (LeftInvariantDerivation (𝓡 d) G) := isLieNilpotent_of_isNilpotent (𝓡 d)
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  apply hleft.injective
  rw [hright,
    ← (LieAlgebra.bchConverges_of_isNilpotent (log g₁) (log g₂)).lieExp_mul_lieExp_eq_bch,
    hright, hright]

private lemma hom_zpow_eq_zsmul {A B : Type*} [Group A] [AddCommGroup B] [Module ℝ B]
    (π : A → B) (hadd : ∀ x y, π (x * y) = π x + π y) (hone : π 1 = 0)
    (y : A) (z : ℤ) : π (y ^ z) = (z : ℝ) • π y := by
  induction z using Int.induction_on with
  | zero => simp [hone]
  | succ _ ihn => rw [zpow_add_one, hadd, ihn, Int.cast_add, Int.cast_one, add_smul, one_smul]
  | pred _ ihn =>
    have hinv : π y⁻¹ = -π y := by
      have h := hadd y y⁻¹
      rw [mul_inv_cancel, hone] at h
      exact eq_neg_of_add_eq_zero_right h.symm
    rw [zpow_sub_one, hadd, ihn, hinv, Int.cast_sub, Int.cast_one, sub_smul, one_smul,
      sub_eq_add_neg]

private lemma hom_list_prod_eq_sum {A B : Type*} [Monoid A] [AddCommMonoid B]
    (π : A → B) (hadd : ∀ x y, π (x * y) = π x + π y) (hone : π 1 = 0)
    (L : List A) : π L.prod = (L.map π).sum := by
  induction L with
  | nil => simp [hone]
  | cons a L ihL => rw [List.prod_cons, hadd, ihL, List.map_cons, List.sum_cons]

private lemma list_ofFn_add {α : Type*} (a b : ℕ) (f : Fin (a + b) → α) :
    List.ofFn f =
      List.ofFn (fun i : Fin a ↦ f ⟨i.val, by omega⟩) ++
        List.ofFn (fun j : Fin b ↦ f ⟨a + j.val, by omega⟩) := by
  refine List.ext_get (by simp) fun j hj₁ hj₂ ↦ ?_
  simp only [List.get_eq_getElem, List.getElem_ofFn]
  by_cases hj : j < a
  · rw [List.getElem_append_left (by simpa using hj), List.getElem_ofFn]
  · have hj_ge : a ≤ j := not_lt.mp hj
    rw [List.getElem_append_right (by simpa [List.length_ofFn] using hj_ge), List.getElem_ofFn]
    simp only [List.length_ofFn]
    exact congrArg f (Fin.ext (Nat.add_sub_cancel' hj_ge).symm)

private lemma list_ofFn_split {α : Type*} {n a b : ℕ} (h : n = a + b) (f : Fin n → α) :
    List.ofFn f =
      List.ofFn (fun i : Fin a ↦ f ⟨i.val, by omega⟩) ++
        List.ofFn (fun j : Fin b ↦ f ⟨a + j.val, by omega⟩) := by
  subst h
  exact list_ofFn_add a b f

private abbrev lcSub (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] (i : ℕ) :
    Submodule ℝ (LeftInvariantDerivation (𝓡 d) G) :=
  (_root_.LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) i).toSubmodule

private abbrev lcQuot (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] (i : ℕ) : Type _ :=
  lcSub d G i ⧸ (lcSub d G (i + 1)).comap (lcSub d G i).subtype

private abbrev lcMkQ (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] (i : ℕ) :
    lcSub d G i →ₗ[ℝ] lcQuot d G i :=
  ((lcSub d G (i + 1)).comap (lcSub d G i).subtype).mkQ

private abbrev lcGroupMap {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
    {log : G → LeftInvariantDerivation (𝓡 d) G}
    (hleft : Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)))
    (hright : Function.RightInverse log (lieExp (I := 𝓡 d) (G := G)))
    (i : ℕ) (x : Group.lowerCentralFiltration G i) : lcQuot d G i :=
  lcMkQ d G i ⟨log x.val,
      (mem_lowerCentralFiltration_iff_log_mem hleft hright i x.val).mp x.property⟩

private lemma lcGroupMap_mul {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
    {log : G → LeftInvariantDerivation (𝓡 d) G}
    (hleft : Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)))
    (hright : Function.RightInverse log (lieExp (I := 𝓡 d) (G := G)))
    {s : ℕ} (hbot : lcSub d G (s + 1) = ⊥)
    (i : ℕ) (x y : Group.lowerCentralFiltration G i) :
    lcGroupMap hleft hright i (x * y) =
      lcGroupMap hleft hright i x + lcGroupMap hleft hright i y := by
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : LieModule.IsNilpotent (LeftInvariantDerivation (𝓡 d) G)
      (LeftInvariantDerivation (𝓡 d) G) := isLieNilpotent_of_isNilpotent (𝓡 d)
  dsimp only [lcGroupMap, lcMkQ]
  rw [← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · have htop1 : (lcSub d G 1).comap (lcSub d G 0).subtype = ⊤ := by
      rw [eq_top_iff]
      intro z _
      change z.val ∈ (_root_.LieAlgebra.lowerCentralFiltration ℝ
        (LeftInvariantDerivation (𝓡 d) G) 1).toSubmodule
      rw [_root_.LieAlgebra.lowerCentralFiltration_one]
      trivial
    rw [htop1]
    trivial
  · change (log (x.val * y.val) - (log x.val + log y.val)) ∈ lcSub d G (i + 1)
    rw [log_mul_eq_bch hleft hright, LieAlgebra.bch_eq_sum_of_lowerCentral_eq_bot hbot]
    have hsum : (∑ n ∈ Finset.range (s + 1), _root_.LieAlgebra.bchTerm n (log x.val) (log y.val)) -
        (log x.val + log y.val) =
        ∑ n ∈ Finset.Ico 2 (s + 1), _root_.LieAlgebra.bchTerm n (log x.val) (log y.val) := by
      rcases le_or_gt (s + 1) 2 with hs2 | hs2
      · have h02 : ∑ n ∈ Finset.range (s + 1),
            _root_.LieAlgebra.bchTerm n (log x.val) (log y.val) =
            ∑ n ∈ Finset.range 2, _root_.LieAlgebra.bchTerm n (log x.val) (log y.val) := by
          refine Finset.sum_subset (Finset.range_mono hs2) fun n _ hns ↦ ?_
          rw [Finset.mem_range, not_lt] at hns
          exact LieAlgebra.bchTerm_eq_zero_of_lowerCentral_eq_bot hbot _ _ hns
        rw [h02, Finset.sum_range_succ, Finset.sum_range_one, _root_.LieAlgebra.bchTerm_zero,
          _root_.LieAlgebra.bchTerm_one, zero_add, sub_self,
          Finset.Ico_eq_empty_of_le hs2, Finset.sum_empty]
      · have hsplit : Finset.range (s + 1) = Finset.range 2 ∪ Finset.Ico 2 (s + 1) := by
          ext n; simp; omega
        rw [hsplit, Finset.sum_union (by simp [Finset.disjoint_iff_ne]; omega),
          Finset.sum_range_succ, Finset.sum_range_one, _root_.LieAlgebra.bchTerm_zero,
          _root_.LieAlgebra.bchTerm_one, zero_add, add_sub_cancel_left]
    rw [hsum]
    refine sum_mem fun n hn ↦ ?_
    dsimp only [lcSub]
    rw [_root_.LieAlgebra.lowerCentralFiltration_succ_of_pos hi_pos]
    exact bchTerm_mem_comm_lieIdeal _
      ((mem_lowerCentralFiltration_iff_log_mem hleft hright i x.val).mp x.property)
      ((mem_lowerCentralFiltration_iff_log_mem hleft hright i y.val).mp y.property) n
      (Finset.mem_Ico.mp hn).1

private lemma lcGroupMap_one {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
    {log : G → LeftInvariantDerivation (𝓡 d) G}
    (hleft : Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)))
    (hright : Function.RightInverse log (lieExp (I := 𝓡 d) (G := G)))
    {s : ℕ} (hbot : lcSub d G (s + 1) = ⊥) (i : ℕ) :
    lcGroupMap hleft hright i 1 = 0 := by
  have h := lcGroupMap_mul hleft hright hbot i 1 1
  rw [mul_one] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private lemma lcGroupMap_eq_zero_iff {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [T2Space G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [LieGroup (𝓡 d) ∞ G] [SimplyConnectedSpace G] [Group.IsNilpotent G]
    {log : G → LeftInvariantDerivation (𝓡 d) G}
    (hleft : Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)))
    (hright : Function.RightInverse log (lieExp (I := 𝓡 d) (G := G)))
    (i : ℕ) (x : Group.lowerCentralFiltration G i) :
    lcGroupMap hleft hright i x = 0 ↔ x.val ∈ Group.lowerCentralFiltration G (i + 1) := by
  dsimp only [lcGroupMap, lcMkQ]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact (mem_lowerCentralFiltration_iff_log_mem hleft hright (i + 1) x.val).symm

private lemma isCocompact_subgroupOf_lowerCentralFiltration (d : ℕ) (G : Type*) [Group G]
    [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (N : Subgroup G) [PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice N] (j : ℕ) :
    (N.subgroupOf (Group.lowerCentralFiltration G j)).IsCocompact := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  have _ := isCocompact_lowerCentralFiltration_of_isCocompact (d := d) N j
  let _ : CompactSpace ((Group.lowerCentralFiltration G j) ⧸
      (((Group.lowerCentralFiltration N j).map N.subtype).subgroupOf
        (Group.lowerCentralFiltration G j))) :=
    Subgroup.IsCocompact.compactSpace_quotient
  have hle : (((Group.lowerCentralFiltration N j).map N.subtype).subgroupOf
        (Group.lowerCentralFiltration G j)) ≤
      N.subgroupOf (Group.lowerCentralFiltration G j) := by
    rintro ⟨y, _⟩ ⟨z, _, hz⟩
    change y ∈ N
    have hz_val : z.val = y := hz
    exact hz_val ▸ z.property
  let f : ((Group.lowerCentralFiltration G j) ⧸
        (((Group.lowerCentralFiltration N j).map N.subtype).subgroupOf
          (Group.lowerCentralFiltration G j))) →
      ((Group.lowerCentralFiltration G j) ⧸
        (N.subgroupOf (Group.lowerCentralFiltration G j))) :=
    Quotient.lift QuotientGroup.mk fun x y hxy ↦ by
      change (QuotientGroup.leftRel _) x y at hxy
      rw [QuotientGroup.leftRel_apply] at hxy
      exact QuotientGroup.eq.mpr (hle hxy)
  have hf_cont : Continuous f :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientGroup.continuous_mk
  have hf_surj : Function.Surjective f := fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨QuotientGroup.mk x, rfl⟩
  refine ⟨isCompact_univ_iff.mp ?_⟩
  rw [← Set.range_eq_univ.mpr hf_surj, ← Set.image_univ]
  exact isCompact_univ.image hf_cont

private lemma discreteTopology_step_lattice (d : ℕ) (G : Type*) [Group G]
    [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (N : Subgroup G) [hN : PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice N]
    {log : G → LeftInvariantDerivation (𝓡 d) G}
    (hleft : Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)))
    (hright : Function.RightInverse log (lieExp (I := 𝓡 d) (G := G)))
    {s : ℕ} (hbot : lcSub d G (s + 1) = ⊥) (i : ℕ)
    (eV : lcQuot d G i ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (lcQuot d G i))))
    (eHomeo : lcQuot d G i ≃ₜ EuclideanSpace ℝ (Fin (Module.finrank ℝ (lcQuot d G i))))
    (heHomeo : ∀ v, eHomeo v = eV v)
    (Λ : _root_.AddSubgroup (lcQuot d G i))
    (hΛ : Λ.carrier =
      {v | ∃ x ∈ N.subgroupOf (Group.lowerCentralFiltration G i),
        lcGroupMap hleft hright i x = v}) :
    DiscreteTopology Λ := by
  classical
  have _ : T2Space (lcQuot d G i) := eHomeo.symm.t2Space
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : DiscreteTopology N := hN.discreteTopology
  have hN_closed : IsClosed (N : Set G) := N.isClosed_of_discreteTopology
  have _ : LocallyCompactSpace G :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) G
  have hGi1_closed : IsClosed (Group.lowerCentralFiltration G (i + 1) : Set G) :=
    (lowerCentralFiltration_quotientMap d G (i + 1)).1
  have _ : LocallyCompactSpace (Group.lowerCentralFiltration G (i + 1)) :=
    hGi1_closed.locallyCompactSpace
  obtain ⟨K1, hK1_comp, hK1_cov⟩ :=
    (isCocompact_subgroupOf_lowerCentralFiltration d G N (i + 1)).exists_isCompact_mul_eq_univ
  obtain ⟨σ, hσ⟩ := (lcMkQ d G i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.Quotient.mk_surjective _))
  let B : Set (lcQuot d G i) := eHomeo ⁻¹' Metric.ball 0 1
  let Bbar : Set (lcQuot d G i) := eHomeo ⁻¹' Metric.closedBall 0 1
  have hB_open : IsOpen B := Metric.isOpen_ball.preimage eHomeo.continuous
  have hB_zero : (0 : lcQuot d G i) ∈ B := by
    change eHomeo (0 : lcQuot d G i) ∈ Metric.ball 0 1
    have hz : eV (0 : lcQuot d G i) = 0 := map_zero eV.toAddMonoidHom
    rw [heHomeo 0, hz]
    exact Metric.mem_ball_self zero_lt_one
  have hBbar_comp : IsCompact Bbar :=
    eHomeo.isCompact_preimage.mpr (isCompact_closedBall 0 1)
  let liftG : lcQuot d G i → Group.lowerCentralFiltration G i := fun v ↦
    ⟨lieExp (I := 𝓡 d) (σ v).val,
      (mem_lowerCentralFiltration_iff_log_mem hleft hright i _).mpr
        (by rw [hleft]; exact (σ v).property)⟩
  have hliftG_cont : Continuous liftG := by
    have hσ_cont : Continuous σ := by
      have hc : Continuous (fun z : EuclideanSpace ℝ (Fin (Module.finrank ℝ (lcQuot d G i))) ↦
          σ (eV.symm z)) :=
        (σ.comp eV.symm.toLinearMap).continuous_of_finiteDimensional
      have hfun : (σ : lcQuot d G i → lcSub d G i) = (fun z ↦ σ (eV.symm z)) ∘ eHomeo :=
        funext fun v ↦ by simp [heHomeo]
      rw [hfun]
      exact hc.comp eHomeo.continuous
    exact Continuous.subtype_mk
      ((contMDiff_lieExp (I := 𝓡 d) (G := G)).continuous.comp
        (continuous_subtypeVal.comp hσ_cont)) _
  have hπ_liftG : ∀ v : lcQuot d G i, lcGroupMap hleft hright i (liftG v) = v := fun v ↦ by
    dsimp only [lcGroupMap, lcMkQ, liftG]
    have hlog_eq : (⟨log (lieExp (I := 𝓡 d) (σ v).val),
        by rw [hleft]; exact (σ v).property⟩ : lcSub d G i) = σ v := Subtype.ext (hleft _)
    rw [hlog_eq]
    exact congrFun (congrArg DFunLike.coe hσ) v
  let incl : Group.lowerCentralFiltration G (i + 1) → Group.lowerCentralFiltration G i :=
    fun y ↦ ⟨y.val, by
      rcases i with _ | k
      · rw [Group.lowerCentralFiltration_zero]; trivial
      · let z : G := y.val
        have hz : z ∈ Group.lowerCentralFiltration G (k + 1 + 1) := y.property
        change z ∈ Group.lowerCentralFiltration G (k + 1)
        rw [Group.lowerCentralFiltration_succ] at hz ⊢
        exact Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (Nat.le_succ k) hz⟩
  let M : Set G := ((fun v ↦ (liftG v).val) '' Bbar) * ((fun y ↦ y.val) '' K1)
  have hM_comp : IsCompact M :=
    (hBbar_comp.image (continuous_subtypeVal.comp hliftG_cont)).mul
      (hK1_comp.image continuous_subtypeVal)
  have hNM_disc : DiscreteTopology ↥((N : Set G) ∩ M) :=
    DiscreteTopology.of_continuous_injective
      (f := fun x : ↥((N : Set G) ∩ M) ↦ (⟨x.val, x.property.1⟩ : N))
      (Continuous.subtype_mk continuous_subtypeVal _)
      fun a b hab ↦ Subtype.ext (congrArg (fun x : N ↦ x.val) hab)
  have hNM_fin : ((N : Set G) ∩ M).Finite :=
    (hM_comp.inter_left hN_closed).finite isDiscrete_of_discreteTopology
  have hsub_B : (Λ : Set (lcQuot d G i)) ∩ B ⊆
      (fun x : ↥((N : Set G) ∩ M) ↦
        if hx : x.val ∈ Group.lowerCentralFiltration G i then
          lcGroupMap hleft hright i ⟨x.val, hx⟩
        else 0) '' Set.univ := by
    intro v ⟨hvΛ, hvB⟩
    have hvΛ' : v ∈ Λ.carrier := hvΛ
    rw [hΛ] at hvΛ'
    obtain ⟨x, hxN, rfl⟩ := hvΛ'
    let g : Group.lowerCentralFiltration G i := liftG (lcGroupMap hleft hright i x)
    have hπ_gx : lcGroupMap hleft hright i (g⁻¹ * x) = 0 := by
      have hadd := lcGroupMap_mul hleft hright hbot i g (g⁻¹ * x)
      rw [mul_inv_cancel_left] at hadd
      have hpg : lcGroupMap hleft hright i g = lcGroupMap hleft hright i x :=
        hπ_liftG (lcGroupMap hleft hright i x)
      rw [hpg] at hadd
      exact add_left_cancel (hadd.symm.trans (add_zero _).symm)
    have hgx_mem : (g⁻¹ * x).val ∈ Group.lowerCentralFiltration G (i + 1) :=
      (lcGroupMap_eq_zero_iff hleft hright i (g⁻¹ * x)).mp hπ_gx
    have hgx_cov : (⟨(g⁻¹ * x).val, hgx_mem⟩ : Group.lowerCentralFiltration G (i + 1)) ∈
        K1 * ((N.subgroupOf (Group.lowerCentralFiltration G (i + 1)) : Set _)) := by
      rw [hK1_cov]; trivial
    obtain ⟨k, hkK1, y, hyN, hky⟩ := Set.mem_mul.mp hgx_cov
    have hval_eq : x.val * y.val⁻¹ = g.val * k.val := by
      have h1 : g.val⁻¹ * x.val = k.val * y.val := (congrArg Subtype.val hky).symm
      calc x.val * y.val⁻¹ = g.val * ((g.val⁻¹ * x.val) * y.val⁻¹) := by group
        _ = g.val * ((k.val * y.val) * y.val⁻¹) := by rw [h1]
        _ = g.val * k.val := by group
    have hxy_N : x.val * y.val⁻¹ ∈ N := N.mul_mem hxN (N.inv_mem hyN)
    have hxy_M : x.val * y.val⁻¹ ∈ M := by
      rw [hval_eq]
      have hv_bar : lcGroupMap hleft hright i x ∈ Bbar :=
        Metric.ball_subset_closedBall
          (α := EuclideanSpace ℝ (Fin (Module.finrank ℝ (lcQuot d G i)))) hvB
      exact Set.mul_mem_mul ⟨lcGroupMap hleft hright i x, hv_bar, rfl⟩ ⟨k, hkK1, rfl⟩
    have hy_zero : lcGroupMap hleft hright i (incl y) = 0 :=
      (lcGroupMap_eq_zero_iff hleft hright i (incl y)).mpr y.property
    have hπ_xy : lcGroupMap hleft hright i (x * (incl y)⁻¹) = lcGroupMap hleft hright i x := by
      have hadd := lcGroupMap_mul hleft hright hbot i (x * (incl y)⁻¹) (incl y)
      rw [inv_mul_cancel_right, hy_zero, add_zero] at hadd
      exact hadd.symm
    refine ⟨⟨x.val * y.val⁻¹, hxy_N, hxy_M⟩, Set.mem_univ _, ?_⟩
    have hxGi : x.val * y.val⁻¹ ∈ Group.lowerCentralFiltration G i := (x * (incl y)⁻¹).property
    dsimp only
    rw [dite_eq_left hxGi]
    exact hπ_xy
  have hB_fin : ((Λ : Set (lcQuot d G i)) ∩ B).Finite := by
    have _ : Finite ↥((N : Set G) ∩ M) := hNM_fin.to_subtype
    rw [Set.image_univ] at hsub_B
    exact (Set.finite_range _).subset hsub_B
  let S : Set (lcQuot d G i) := sdiff ((Λ : Set (lcQuot d G i)) ∩ B) {0}
  have hS_closed : IsClosed S := @Set.Finite.isClosed _ _ T2Space.t1Space S
    (hB_fin.subset Set.sdiff_subset)
  let U : Set (lcQuot d G i) := sdiff B S
  have hU_open : IsOpen U := hB_open.sdiff hS_closed
  have hU_zero : (Subtype.val ⁻¹' U : Set Λ) = {0} := by
    ext ⟨v, hv⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, U, S, Set.mem_sdiff, Set.mem_inter_iff,
      SetLike.mem_coe, Subtype.ext_iff, AddSubgroup.coe_zero]
    by_cases hv0 : v = 0
    · simp [hv0, hB_zero]
    · simp [hv, hv0]
  have h0_open : IsOpen ({(0 : Λ)} : Set Λ) := by
    rw [← hU_zero]
    exact hU_open.preimage continuous_subtypeVal
  refine discreteTopology_iff_isOpen_singleton.mpr fun a ↦ ?_
  have hsub_cont : Continuous (fun x : Λ ↦ x - a) := by
    let f : lcQuot d G i → lcQuot d G i := fun v ↦ eHomeo.symm (eHomeo v - eHomeo a.val)
    have hf_cont : Continuous f := eHomeo.symm.continuous.comp
      (eHomeo.continuous.sub continuous_const)
    have hsub_eq : (fun y : Λ ↦ y - a) = fun y : Λ ↦
        ⟨f y.val, by
          have hval : f y.val = y.val - a.val := by
            change eHomeo.symm (eHomeo y.val - eHomeo a.val) = y.val - a.val
            have hsub : eV (y.val - a.val) = eV y.val - eV a.val :=
                map_sub eV.toAddMonoidHom y.val a.val
            rw [heHomeo y.val, heHomeo a.val, ← hsub, ← heHomeo (y.val - a.val),
              eHomeo.symm_apply_apply]
          rw [hval]
          exact Λ.sub_mem y.property a.property⟩ := by
      ext y
      change y.val - a.val = eHomeo.symm (eHomeo y.val - eHomeo a.val)
      have hsub : eV (y.val - a.val) = eV y.val - eV a.val := map_sub eV.toAddMonoidHom y.val a.val
      rw [heHomeo y.val, heHomeo a.val, ← hsub, ← heHomeo (y.val - a.val),
        eHomeo.symm_apply_apply]
    rw [hsub_eq]
    exact Continuous.subtype_mk (hf_cont.comp continuous_subtypeVal) _
  have hpre : (fun x : Λ ↦ x - a) ⁻¹' {0} = {a} := by
    ext x; simp [sub_eq_zero]
  rw [← hpre]
  exact h0_open.preimage hsub_cont

private lemma exists_step_basis_of_isUniformLattice (d : ℕ) (G : Type*) [Group G]
    [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (N : Subgroup G) [hN : PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice N]
    {log : G → LeftInvariantDerivation (𝓡 d) G}
    (hlog_sm : ContMDiff (𝓡 d) 𝓘(ℝ, LeftInvariantDerivation (𝓡 d) G) ∞ log)
    (hleft : Function.LeftInverse log (lieExp (I := 𝓡 d) (G := G)))
    (hright : Function.RightInverse log (lieExp (I := 𝓡 d) (G := G)))
    {s : ℕ} (hbot : lcSub d G (s + 1) = ⊥) (i : ℕ) :
    ∃ (d_i : ℕ) (_ : d_i = Module.finrank ℝ (lcQuot d G i))
      (a : Fin d_i → Group.lowerCentralFiltration G i),
      LinearIndependent ℝ (fun r ↦ lcGroupMap hleft hright i (a r)) ∧
      Submodule.span ℝ (Set.range (fun r ↦ lcGroupMap hleft hright i (a r))) = ⊤ ∧
      (∀ x ∈ N.subgroupOf (Group.lowerCentralFiltration G i),
        ∃ k : Fin d_i → ℤ,
          lcGroupMap hleft hright i x =
            ∑ r : Fin d_i, (k r : ℝ) • lcGroupMap hleft hright i (a r)) ∧
      (∀ r : Fin d_i, (a r).val ∈ N) := by
  classical
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hcoc_I := isCocompact_subgroupOf_lowerCentralFiltration d G N
  let V_space := lcQuot d G
  let q_L := lcMkQ d G
  let π_map := lcGroupMap hleft hright
  have hπ_add := lcGroupMap_mul hleft hright hbot
  have hπ_one := lcGroupMap_one hleft hright hbot
  have hπ_surj : Function.Surjective (π_map i) := fun v ↦ by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    refine ⟨⟨lieExp (I := 𝓡 d) u.val,
      (mem_lowerCentralFiltration_iff_log_mem hleft hright i _).mpr
        (by rw [hleft]; exact u.property)⟩, ?_⟩
    dsimp only [π_map, lcGroupMap, q_L, lcMkQ]
    rw [Submodule.mkQ_apply]
    congr 1
    exact Subtype.ext (hleft u.val)
  have hπ_cont : Continuous (π_map i) :=
    QuotientAddGroup.continuous_mk.comp
      (Continuous.subtype_mk (hlog_sm.continuous.comp continuous_subtypeVal) _)
  let Λ : _root_.AddSubgroup (V_space i) :=
    { carrier := {v | ∃ x ∈ N.subgroupOf (Group.lowerCentralFiltration G i), π_map i x = v}
      zero_mem' := ⟨1, N.one_mem, hπ_one i⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, Subgroup.mul_mem _ hx hy, hπ_add i x y⟩
      neg_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨x⁻¹, Subgroup.inv_mem _ hx, ?_⟩
        have hadd := hπ_add i x x⁻¹
        rw [mul_inv_cancel, hπ_one i] at hadd
        exact eq_neg_of_add_eq_zero_right hadd.symm }
  let d_i := Module.finrank ℝ (V_space i)
  let bV := Module.finBasis ℝ (V_space i)
  let eV : V_space i ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d_i) :=
    bV.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin d_i → ℝ)).symm
  have heV_cont : Continuous eV :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
      (eV.toLinearMap.comp (q_L i)).continuous_of_finiteDimensional
  have heV_symm_cont : Continuous eV.symm := eV.symm.toLinearMap.continuous_of_finiteDimensional
  let eHomeo : V_space i ≃ₜ EuclideanSpace ℝ (Fin d_i) :=
    ⟨eV.toEquiv, heV_cont, heV_symm_cont⟩
  have _ : T2Space (V_space i) := eHomeo.symm.t2Space
  have hΛ_coc : _root_.AddSubgroup.IsCocompact Λ := by
    have _ := hcoc_I i
    have _ : CompactSpace ((Group.lowerCentralFiltration G i) ⧸
        (N.subgroupOf (Group.lowerCentralFiltration G i))) :=
      Subgroup.IsCocompact.compactSpace_quotient
    let qMap : ((Group.lowerCentralFiltration G i) ⧸
        (N.subgroupOf (Group.lowerCentralFiltration G i))) → (V_space i ⧸ Λ) :=
      Quotient.lift (QuotientAddGroup.mk ∘ π_map i) fun x y hxy ↦ by
        change (QuotientGroup.leftRel _) x y at hxy
        rw [QuotientGroup.leftRel_apply] at hxy
        apply QuotientAddGroup.eq.mpr
        change -(π_map i x) + π_map i y ∈ Λ
        have hneg : -(π_map i x) = π_map i x⁻¹ := by
          have h := hπ_add i x x⁻¹
          rw [mul_inv_cancel, hπ_one i] at h
          exact (eq_neg_of_add_eq_zero_right h.symm).symm
        rw [hneg, ← hπ_add i x⁻¹ y]
        exact ⟨x⁻¹ * y, hxy, rfl⟩
    have hq_cont : Continuous qMap :=
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
        (QuotientAddGroup.continuous_mk.comp hπ_cont)
    have hq_surj : Function.Surjective qMap := fun q ↦ by
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨x, rfl⟩ := hπ_surj v
      exact ⟨QuotientGroup.mk x, rfl⟩
    refine ⟨isCompact_univ_iff.mp ?_⟩
    rw [← Set.range_eq_univ.mpr hq_surj, ← Set.image_univ]
    exact isCompact_univ.image hq_cont
  have hΛ_disc : DiscreteTopology Λ :=
    discreteTopology_step_lattice d G N hleft hright hbot i eV eHomeo
      (fun _ ↦ rfl) Λ rfl
  let Λ_E : _root_.AddSubgroup (EuclideanSpace ℝ (Fin d_i)) := Λ.map eV.toAddMonoidHom
  have hΛE_coc : _root_.AddSubgroup.IsCocompact Λ_E := by
    have _ : CompactSpace (V_space i ⧸ Λ) := hΛ_coc.compactSpace_quotient
    let qE : (V_space i ⧸ Λ) → (EuclideanSpace ℝ (Fin d_i) ⧸ Λ_E) :=
      Quotient.lift (QuotientAddGroup.mk ∘ eHomeo) fun v w hvw ↦ by
        change (QuotientAddGroup.leftRel _) v w at hvw
        rw [QuotientAddGroup.leftRel_apply] at hvw
        apply QuotientAddGroup.eq.mpr
        change -(eV v) + eV w ∈ Λ_E
        have hneg : eV (-v) = -(eV v) := map_neg eV.toAddMonoidHom v
        have hadd : eV (-v + w) = eV (-v) + eV w := map_add eV.toAddMonoidHom (-v) w
        rw [← hneg, ← hadd]
        exact ⟨-v + w, hvw, rfl⟩
    have hqE_cont : Continuous qE :=
      (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
        (QuotientAddGroup.continuous_mk.comp eHomeo.continuous)
    have hqE_surj : Function.Surjective qE := fun q ↦ by
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective q
      exact ⟨QuotientAddGroup.mk (eHomeo.symm z), by
        change QuotientAddGroup.mk (eHomeo (eHomeo.symm z)) = QuotientAddGroup.mk z
        rw [eHomeo.apply_symm_apply]⟩
    refine ⟨isCompact_univ_iff.mp ?_⟩
    rw [← Set.range_eq_univ.mpr hqE_surj, ← Set.image_univ]
    exact isCompact_univ.image hqE_cont
  have hΛE_disc : DiscreteTopology Λ_E :=
    DiscreteTopology.of_continuous_injective
      (f := fun z : Λ_E ↦ (⟨eHomeo.symm z.val, by
        obtain ⟨v, hv, hvz⟩ := z.property
        have : eV.symm z.val = v := eV.symm_apply_eq.mpr hvz.symm
        simpa [eHomeo, this] using hv⟩ : Λ))
      (Continuous.subtype_mk (eHomeo.symm.continuous.comp continuous_subtypeVal)
        (fun z ↦ by
          obtain ⟨v, hv, hvz⟩ := z.property
          have : eV.symm z.val = v := eV.symm_apply_eq.mpr hvz.symm
          simpa [eHomeo, this] using hv))
      fun a b hab ↦ Subtype.ext (eHomeo.symm.injective (congrArg Subtype.val hab))
  have _ : Λ_E.IsUniformLattice := ⟨hΛE_disc⟩
  obtain ⟨bE, hbE_range⟩ := AddSubgroup.exists_basis_of_isUniformLattice Λ_E
  let bE_fin : Module.Basis (Fin d_i) ℝ (EuclideanSpace ℝ (Fin d_i)) :=
    bE.reindex (finCongr finrank_euclideanSpace_fin)
  let b_i : Module.Basis (Fin d_i) ℝ (V_space i) := bE_fin.map eV.symm
  have hΛ_range : (Λ : Set (V_space i)) =
      Set.range (fun k : Fin d_i → ℤ ↦ ∑ r : Fin d_i, (k r : ℝ) • b_i r) := by
    ext v
    have hv : v ∈ Λ ↔ eV v ∈ Λ_E :=
      ⟨fun h ↦ ⟨v, h, rfl⟩, fun ⟨w, hw, hwe⟩ ↦ (eV.injective hwe) ▸ hw⟩
    rw [SetLike.mem_coe, hv, ← SetLike.mem_coe, hbE_range]
    simp only [Set.mem_range]
    let e := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d_i))
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨fun r ↦ k (e.symm r), ?_⟩
      apply eV.injective
      have hms : eV (∑ x : Fin d_i, (k (e.symm x) : ℝ) • b_i x) =
          ∑ x : Fin d_i, eV ((k (e.symm x) : ℝ) • b_i x) :=
        _root_.map_sum eV.toAddMonoidHom _ _
      rw [hms]
      have hlhs : (∑ x : Fin d_i, eV ((k (e.symm x) : ℝ) • b_i x)) =
          ∑ x : Fin d_i, (k (e.symm x) : ℝ) • bE (e.symm x) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [b_i, bE_fin]
        have hsm : eV ((k (e.symm j) : ℝ) • eV.symm (bE (e.symm j))) =
            (k (e.symm j) : ℝ) • eV (eV.symm (bE (e.symm j))) := LinearEquiv.map_smul eV _ _
        rw [Module.Basis.map_apply, Module.Basis.reindex_apply, hsm, LinearEquiv.apply_symm_apply]
      rw [hlhs, ← hk]
      exact Fintype.sum_equiv e.symm _ _ fun j ↦ rfl
    · rintro ⟨k, hk⟩
      refine ⟨fun j ↦ k (e j), ?_⟩
      have hmap := congrArg eV hk
      have hms : eV (∑ x : Fin d_i, (k x : ℝ) • b_i x) =
          ∑ x : Fin d_i, eV ((k x : ℝ) • b_i x) :=
        _root_.map_sum eV.toAddMonoidHom _ _
      rw [hms] at hmap
      have hlhs : (∑ x : Fin d_i, eV ((k x : ℝ) • b_i x)) =
          ∑ x : Fin d_i, (k x : ℝ) • bE (e.symm x) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [b_i, bE_fin]
        have hsm : eV ((k j : ℝ) • eV.symm (bE (e.symm j))) =
            (k j : ℝ) • eV (eV.symm (bE (e.symm j))) := LinearEquiv.map_smul eV _ _
        rw [Module.Basis.map_apply, Module.Basis.reindex_apply, hsm, LinearEquiv.apply_symm_apply]
      rw [hlhs] at hmap
      rw [← hmap]
      exact Fintype.sum_equiv e _ _ fun j ↦ by simp
  have ha_exists : ∀ r : Fin d_i,
      ∃ x : Group.lowerCentralFiltration G i, x.val ∈ N ∧ π_map i x = b_i r := fun r ↦ by
    have hmem : b_i r ∈ (Λ : Set (V_space i)) := by
      rw [hΛ_range]
      refine ⟨Pi.single r 1, ?_⟩
      dsimp only
      rw [Finset.sum_eq_single r (fun r' _ hr' ↦ by simp [Pi.single_eq_of_ne hr'])
        (fun hr ↦ absurd (Finset.mem_univ r) hr)]
      simp
    exact hmem
  choose a haN haπ using ha_exists
  refine ⟨d_i, rfl, a, ?_, ?_, ?_, haN⟩
  · rw [show (fun r ↦ π_map i (a r)) = b_i from funext haπ]; exact b_i.linearIndependent
  · rw [show (fun r ↦ π_map i (a r)) = b_i from funext haπ]; exact b_i.span_eq
  · intro x hxN
    have hxΛ : π_map i x ∈ (Λ : Set (V_space i)) := ⟨x, hxN, rfl⟩
    rw [hΛ_range] at hxΛ
    obtain ⟨k, hk⟩ := hxΛ
    exact ⟨k, hk.symm.trans (Finset.sum_congr rfl fun r _ ↦ congrArg ((k r : ℝ) • ·) (haπ r).symm)⟩

/-- **Existence of Filtration-Adapted Mal'cev Basis of a Uniform Lattice** (Mal'cev 1949,
Theorem 4; Raghunathan 1972, Theorem 2.12; Corwin--Greenleaf 1990, Theorem 5.1.8): every uniform
lattice `N` in a connected, simply connected, nilpotent, Hausdorff, second-countable smooth real
Lie group `G` admits a basis `X` of `𝔤` adapted to the lower central filtration of `𝔤` with
`N = malcevCoordInv X '' ℤ^d`. -/
theorem exists_adaptedBasis_of_isUniformLattice (d : ℕ) (G : Type*) [Group G]
    [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    [SimplyConnectedSpace G] [Group.IsNilpotent G]
    (N : Subgroup G) [hN : PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice N] :
    ∃ X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G),
      Set.range (fun i : ℕ ↦
        (LieAlgebra.lowerCentralFiltration ℝ (LeftInvariantDerivation (𝓡 d) G) i).toSubmodule) ⊆
        Set.range (fun j : Fin (d + 1) ↦ QuotientGroup.malcevTailSpan X j.val) ∧
      (N : Set G) =
        QuotientGroup.malcevCoordInv X '' Set.range (fun k : Fin d → ℤ ↦ fun r ↦ (k r : ℝ)) := by
  classical
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let 𝔤 := LeftInvariantDerivation (𝓡 d) G
  let _ : FiniteDimensional ℝ 𝔤 :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : LieModule.IsNilpotent 𝔤 𝔤 := isLieNilpotent_of_isNilpotent (𝓡 d)
  have hfinrank : Module.finrank ℝ 𝔤 = d := by
    let e := leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓡 d) (G := G)
    rw [e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  obtain ⟨log, hlog_sm, hleft, hright⟩ := nilpotent_exists_smooth_lieLog d G
  by_cases hd : d = 0
  · subst hd
    have hsub_g : Subsingleton 𝔤 := Module.finrank_zero_iff.mp hfinrank
    have hsub_G : Subsingleton G := ⟨fun a b ↦ by
      rw [← hright a, ← hright b, Subsingleton.elim (log a) (log b)]⟩
    let X : Module.Basis (Fin 0) ℝ 𝔤 := Module.Basis.empty 𝔤
    refine ⟨X, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      refine ⟨0, ?_⟩
      apply Subsingleton.elim
    · ext g
      simp only [SetLike.mem_coe, Set.mem_image, Set.mem_range]
      exact ⟨fun _ ↦ ⟨0, ⟨0, funext fun r ↦ by simp⟩, Subsingleton.elim _ _⟩,
        fun _ ↦ (Subsingleton.elim g 1) ▸ N.one_mem⟩
  obtain ⟨s₀, hs₀⟩ := (LieModule.isNilpotent_iff ℝ 𝔤 𝔤).mp inferInstance
  let s := max s₀ 1
  have hbot : (_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 1)).toSubmodule = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : x ∈ (_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s₀ + 1)).toSubmodule :=
      LieAlgebra.antitone_lowerCentralFiltration ℝ 𝔤 (by omega : s₀ + 1 ≤ s + 1) hx
    rw [_root_.LieAlgebra.lowerCentralFiltration_succ, hs₀] at hx'
    exact (Submodule.mem_bot ℝ).mp hx'
  have hs_pos : 1 ≤ s := le_max_right s₀ 1
  have hGs_bot : Group.lowerCentralFiltration G (s + 1) = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    rw [← SetLike.mem_coe, nilpotent_lowerCentralFiltration_eq_image_lieExp d G (s + 1)] at hg
    obtain ⟨v, hv, rfl⟩ := hg
    change v ∈ (_root_.LieAlgebra.lowerCentralFiltration ℝ 𝔤 (s + 1)).toSubmodule at hv
    rw [hbot, Submodule.mem_bot] at hv
    rw [hv, lieExp_zero, Subgroup.mem_bot]
  let L_sub := lcSub d G
  let V_space := lcQuot d G
  let q_L := lcMkQ d G
  let π_map := lcGroupMap hleft hright
  have hπ_add := lcGroupMap_mul hleft hright hbot
  have hπ_one := lcGroupMap_one hleft hright hbot
  have hπ_ker := lcGroupMap_eq_zero_iff hleft hright
  have hstep_basis := exists_step_basis_of_isUniformLattice d G N hlog_sm hleft hright hbot
  -- Step 2: Assemble blocks i = 1..s via cut indices
  let d_block : Fin s → ℕ := fun m ↦ (hstep_basis (m.val + 1)).choose
  have hd_block_eq : ∀ m : Fin s, d_block m = Module.finrank ℝ (V_space (m.val + 1)) :=
    fun m ↦ (hstep_basis (m.val + 1)).choose_spec.choose
  have hfinrank_step : ∀ i : ℕ,
      Module.finrank ℝ (L_sub i) =
        Module.finrank ℝ (V_space i) + Module.finrank ℝ (L_sub (i + 1)) :=
    fun i ↦ by
      have hle : L_sub (i + 1) ≤ L_sub i := by
        rcases i with _ | k
        · dsimp only [L_sub, lcSub]
          rw [_root_.LieAlgebra.lowerCentralFiltration_zero]; exact le_top
        · exact LieAlgebra.antitone_lowerCentralFiltration ℝ 𝔤 (Nat.le_succ (k + 1))
      have heq_sub : Module.finrank ℝ ((L_sub (i + 1)).comap (L_sub i).subtype) =
          Module.finrank ℝ (L_sub (i + 1)) := by
        let f : (L_sub (i + 1)).comap (L_sub i).subtype ≃ₗ[ℝ] L_sub (i + 1) :=
          { toFun := fun x ↦ ⟨x.val.val, x.property⟩
            invFun := fun y ↦ ⟨⟨y.val, hle y.property⟩, y.property⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        exact f.finrank_eq
      rw [← heq_sub]
      exact (Submodule.finrank_quotient_add_finrank ((L_sub (i + 1)).comap (L_sub i).subtype)).symm
  have hsum_d : ∑ m : Fin s, d_block m = d := by
    have htele : ∀ k ≤ s,
        (∑ m ∈ Finset.univ.filter (fun m : Fin s ↦ m.val < k), d_block m) +
          Module.finrank ℝ (L_sub (k + 1)) = d := by
      intro k hk
      induction k with
      | zero =>
        simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty, zero_add]
        have hL1 : L_sub (0 + 1) = ⊤ := by
          dsimp only [L_sub, lcSub]; rw [_root_.LieAlgebra.lowerCentralFiltration_one]; rfl
        exact (LinearEquiv.ofEq _ _ hL1).finrank_eq.trans
          ((finrank_top ℝ 𝔤).trans hfinrank)
      | succ k ih =>
        have hk_lt : k < s := hk
        have hsplit : Finset.univ.filter (fun m : Fin s ↦ m.val < k + 1) =
            insert ⟨k, hk_lt⟩ (Finset.univ.filter (fun m : Fin s ↦ m.val < k)) := by
          ext m; simp [Fin.ext_iff]; omega
        rw [hsplit, Finset.sum_insert (by simp), hd_block_eq ⟨k, hk_lt⟩]
        dsimp only
        rw [add_assoc, add_left_comm, ← hfinrank_step (k + 1)]
        exact ih (Nat.le_of_lt hk_lt)
    have hs_tele := htele s le_rfl
    have hfilt : Finset.univ.filter (fun m : Fin s ↦ m.val < s) = Finset.univ := by
      ext m; simp
    have hLs : L_sub (s + 1) = ⊥ := hbot
    have hbot_rank : Module.finrank ℝ (L_sub (s + 1)) = 0 :=
      (LinearEquiv.ofEq _ _ hLs).finrank_eq.trans (finrank_bot ℝ 𝔤)
    rwa [hfilt, hbot_rank, add_zero] at hs_tele
  let cut : ℕ → ℕ := fun k ↦ ∑ m ∈ Finset.univ.filter (fun m : Fin s ↦ m.val < k), d_block m
  have hcut_zero : cut 0 = 0 := by simp [cut]
  have hcut_s : cut s = d := by
    dsimp only [cut]
    rw [show Finset.univ.filter (fun m : Fin s ↦ m.val < s) = Finset.univ from
      Finset.filter_true_of_mem fun m _ ↦ m.isLt]
    exact hsum_d
  have hcut_succ : ∀ k (hk : k < s), cut (k + 1) = cut k + d_block ⟨k, hk⟩ := fun k hk ↦ by
    dsimp only [cut]
    have hsplit : Finset.univ.filter (fun m : Fin s ↦ m.val < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun m : Fin s ↦ m.val < k)) := by
      ext m; simp [Fin.ext_iff]; omega
    rw [hsplit, Finset.sum_insert (by simp), add_comm]
  have hcut_succ_m : ∀ m : Fin s, cut (m.val + 1) = cut m.val + d_block m :=
    fun m ↦ by simpa using hcut_succ m.val m.isLt
  have hcut_mono : Monotone cut := fun a b hab ↦
    Finset.sum_le_sum_of_subset fun m hm ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_lt_of_le (Finset.mem_filter.mp hm).2 hab⟩
  have hcut_le_d : ∀ k ≤ s, cut k ≤ d := fun k hk ↦ hcut_s ▸ hcut_mono hk
  let a_block : ∀ m : Fin s, Fin (d_block m) → Group.lowerCentralFiltration G (m.val + 1) :=
    fun m ↦ (hstep_basis (m.val + 1)).choose_spec.choose_spec.choose
  have ha_li : ∀ m : Fin s, LinearIndependent ℝ (fun r ↦ π_map (m.val + 1) (a_block m r)) :=
    fun m ↦ (hstep_basis (m.val + 1)).choose_spec.choose_spec.choose_spec.1
  have ha_span : ∀ m : Fin s,
      Submodule.span ℝ (Set.range (fun r ↦ π_map (m.val + 1) (a_block m r))) = ⊤ :=
    fun m ↦ (hstep_basis (m.val + 1)).choose_spec.choose_spec.choose_spec.2.1
  have ha_int : ∀ (m : Fin s) (x : Group.lowerCentralFiltration G (m.val + 1)),
      x ∈ N.subgroupOf (Group.lowerCentralFiltration G (m.val + 1)) →
        ∃ k : Fin (d_block m) → ℤ,
          π_map (m.val + 1) x =
              ∑ r : Fin (d_block m), (k r : ℝ) • π_map (m.val + 1) (a_block m r) :=
    fun m ↦ (hstep_basis (m.val + 1)).choose_spec.choose_spec.choose_spec.2.2.1
  have ha_memN : ∀ (m : Fin s) (r : Fin (d_block m)), (a_block m r).val ∈ N :=
    fun m ↦ (hstep_basis (m.val + 1)).choose_spec.choose_spec.choose_spec.2.2.2
  have hfind_block : ∀ j : Fin d, ∃ m : Fin s, cut m.val ≤ j.val ∧ j.val < cut (m.val + 1) :=
      fun j ↦ by
    have hset : (Finset.univ.filter (fun m : Fin s ↦ cut m.val ≤ j.val)).Nonempty :=
      ⟨⟨0, hs_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hcut_zero]⟩⟩
    let m := (Finset.univ.filter (fun m : Fin s ↦ cut m.val ≤ j.val)).max' hset
    have hm_le : cut m.val ≤ j.val := (Finset.mem_filter.mp (Finset.max'_mem _ hset)).2
    have hm_lt : j.val < cut (m.val + 1) := by
      by_contra hnot
      rw [not_lt] at hnot
      by_cases hm1 : m.val + 1 < s
      · have hle := Finset.le_max' (Finset.univ.filter (fun m : Fin s ↦ cut m.val ≤ j.val))
          (⟨m.val + 1, hm1⟩ : Fin s) (by
          change cut (⟨m.val + 1, hm1⟩ : Fin s).val ≤ j.val at hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
        change m.val + 1 ≤ m.val at hle
        omega
      · have hms : m.val + 1 = s := by omega
        rw [hms, hcut_s] at hnot
        exact absurd j.isLt (not_lt.mpr hnot)
    exact ⟨m, hm_le, hm_lt⟩
  let blockOf : Fin d → Fin s := fun j ↦ (hfind_block j).choose
  have hblockOf_spec : ∀ j : Fin d, cut (blockOf j).val ≤ j.val ∧
      j.val < cut ((blockOf j).val + 1) :=
    fun j ↦ (hfind_block j).choose_spec
  let a_all : Fin d → G := fun j ↦
    let m := blockOf j
    let r : Fin (d_block m) := ⟨j.val - cut m.val, by
      have h1 := (hblockOf_spec j).1
      have h2 := (hblockOf_spec j).2
      rw [hcut_succ_m (blockOf j)] at h2
      dsimp only [m]
      omega⟩
    (a_block m r).val
  have ha_all_eval : ∀ (m : Fin s) (r : Fin (d_block m)),
      a_all ⟨cut m.val + r.val, by
        have h1 := hcut_succ_m m
        have h2 := hcut_le_d (m.val + 1) m.isLt
        omega⟩ = (a_block m r).val := fun m r ↦ by
    let j : Fin d := ⟨cut m.val + r.val, by
      have h1 := hcut_succ_m m; have h2 := hcut_le_d (m.val + 1) m.isLt; omega⟩
    have hm_eq : blockOf j = m := by
      have h1 := (hblockOf_spec j).1
      have h2 := (hblockOf_spec j).2
      have hj1 : cut m.val ≤ j.val := Nat.le_add_right _ _
      have hj2 : j.val < cut (m.val + 1) := by
        dsimp [j]; rw [hcut_succ_m m]; omega
      ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : cut ((blockOf j).val + 1) ≤ cut m.val := hcut_mono hlt
        omega
      · have : cut (m.val + 1) ≤ cut (blockOf j).val := hcut_mono hgt
        omega
    have ha_cast : ∀ (m₁ m₂ : Fin s) (_ : m₁ = m₂)
        (r₁ : Fin (d_block m₁)) (r₂ : Fin (d_block m₂)),
        r₁.val = r₂.val → (a_block m₁ r₁).val = (a_block m₂ r₂).val := by
      rintro m₁ _ rfl r₁ r₂ h
      exact congrArg (fun x ↦ (a_block m₁ x).val) (Fin.ext h)
    dsimp only [a_all]
    exact ha_cast (blockOf j) m hm_eq _ r (by simp [j, hm_eq])
  have ha_all_memN : ∀ j : Fin d, a_all j ∈ N := fun j ↦ ha_memN (blockOf j) _
  let X_fun : Fin d → 𝔤 := fun j ↦ log (a_all j)
  have htail_ind : ∀ k ≤ s,
      L_sub (k + 1) = Submodule.span ℝ (X_fun '' {j : Fin d | cut k ≤ j.val}) ∧
      LinearIndependent ℝ (fun p : {j : Fin d // cut k ≤ j.val} ↦ X_fun p.val) := by
    intro k hk
    have hrec : ∀ d' : ℕ, d' ≤ s → ∀ k : ℕ, k = s - d' →
        L_sub (k + 1) = Submodule.span ℝ (X_fun '' {j : Fin d | cut k ≤ j.val}) ∧
        LinearIndependent ℝ (fun p : {j : Fin d // cut k ≤ j.val} ↦ X_fun p.val) := by
      intro d'
      induction d' with
      | zero =>
        intro _ k hk_eq
        have hks : k = s := by omega
        subst hks
        constructor
        · rw [show L_sub (s + 1) = ⊥ from hbot, hcut_s]
          have hemp : ({j : Fin d | d ≤ j.val} : Set (Fin d)) = ∅ := by
            ext j; simp [j.isLt]
          rw [hemp, Set.image_empty, Submodule.span_empty]
        · have hemp : IsEmpty {j : Fin d // cut s ≤ j.val} := ⟨fun p ↦ by
            let j := p.val
            have hp2 : cut s ≤ j.val := p.property
            rw [hcut_s] at hp2
            exact absurd j.isLt (not_lt.mpr hp2)⟩
          exact linearIndependent_empty_type
      | succ d' ih =>
        intro hd' k hk_eq
        have hks : k < s := by omega
        have hk1_eq : k + 1 = s - d' := by omega
        obtain ⟨ih_span, ih_li⟩ := ih (Nat.le_of_lt hd') (k + 1) hk1_eq
        let m : Fin s := ⟨k, hks⟩
        have hcut_m : cut (k + 1) = cut k + d_block m := hcut_succ_m m
        let ePart : {j : Fin d // cut k ≤ j.val} ≃
            Fin (d_block m) ⊕ {j : Fin d // cut (k + 1) ≤ j.val} :=
          { toFun := fun ⟨j, hj⟩ ↦
              if hj1 : j.val < cut (k + 1) then
                Sum.inl ⟨j.val - cut k, by rw [hcut_m] at hj1; omega⟩
              else
                Sum.inr ⟨j, not_lt.mp hj1⟩
            invFun := Sum.elim
              (fun r ↦ ⟨⟨cut k + r.val, by
                have h2 := hcut_le_d (k + 1) hks; omega⟩,
                Nat.le_add_right _ _⟩)
              (fun p ↦ ⟨p.val, le_trans (hcut_mono (Nat.le_succ k)) p.property⟩)
            left_inv := fun ⟨j, hj⟩ ↦ by
              by_cases hj1 : j.val < cut (k + 1)
              · simp only [hj1, ↓reduceDIte, Sum.elim_inl]; ext; exact Nat.add_sub_cancel' hj
              · simp [hj1]
            right_inv := fun u ↦ by
              rcases u with r | ⟨j, hj⟩
              · have hj1 : cut k + r.val < cut (k + 1) := by rw [hcut_m]; omega
                simp [hj1]
              · have hj1 : ¬ j.val < cut (k + 1) := not_lt.mpr hj
                simp [hj1] }
        have hX_inl : ∀ r : Fin (d_block m),
            X_fun (ePart.symm (Sum.inl r)).val = log (a_block m r).val := fun r ↦ by
          dsimp only [ePart, X_fun]
          congr 1
          exact ha_all_eval m r
        have hX_inl_mem : ∀ r : Fin (d_block m),
            X_fun (ePart.symm (Sum.inl r)).val ∈ L_sub (k + 1) := fun r ↦ by
          rw [hX_inl]
          exact (mem_lowerCentralFiltration_iff_log_mem hleft hright (k + 1) _).mp
            (a_block m r).property
        have hX_inr_mem : ∀ p : {j : Fin d // cut (k + 1) ≤ j.val},
            X_fun p.val ∈ L_sub (k + 1 + 1) := fun p ↦ by
          rw [ih_span]
          exact Submodule.subset_span ⟨p.val, p.property, rfl⟩
        have hL_le : L_sub (k + 1 + 1) ≤ L_sub (k + 1) :=
          LieAlgebra.antitone_lowerCentralFiltration ℝ 𝔤 (Nat.le_succ (k + 1))
        constructor
        · apply le_antisymm
          · intro v hv
            let b_m : Module.Basis (Fin (d_block m)) ℝ (V_space (k + 1)) :=
              Module.Basis.mk (ha_li m) (le_of_eq (ha_span m).symm)
            let c : Fin (d_block m) → ℝ := fun r ↦ b_m.repr (q_L (k + 1) ⟨v, hv⟩) r
            have hc : q_L (k + 1) ⟨v, hv⟩ =
                ∑ r : Fin (d_block m), c r • π_map (k + 1) (a_block m r) := by
              have hrep := (b_m.sum_repr (q_L (k + 1) ⟨v, hv⟩)).symm
              rw [hrep]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              dsimp only [c, b_m]
              rw [congrFun (Module.Basis.coe_mk (ha_li m) _) r]
            have hdiff_mem : v - ∑ r : Fin (d_block m), c r • X_fun (ePart.symm (Sum.inl r)).val ∈
                L_sub (k + 1 + 1) := by
              have hv_sub : v - ∑ r : Fin (d_block m),
                  c r • X_fun (ePart.symm (Sum.inl r)).val ∈ L_sub (k + 1) :=
                (L_sub (k + 1)).sub_mem hv
                  (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (hX_inl_mem r))
              have hq_ker : ∀ z : L_sub (k + 1), q_L (k + 1) z = 0 →
                  z.val ∈ L_sub (k + 1 + 1) := fun z hz ↦
                (Submodule.Quotient.mk_eq_zero
                  ((L_sub (k + 1 + 1)).comap (L_sub (k + 1)).subtype)).mp hz
              refine hq_ker ⟨v - ∑ r, c r • X_fun (ePart.symm (Sum.inl r)).val, hv_sub⟩ ?_
              have hmk_eq : (⟨v - ∑ r, c r • X_fun (ePart.symm (Sum.inl r)).val, hv_sub⟩ :
                  L_sub (k + 1)) =
                  ⟨v, hv⟩ - ∑ r : Fin (d_block m),
                    c r • ⟨X_fun (ePart.symm (Sum.inl r)).val, hX_inl_mem r⟩ :=
                Subtype.ext (by simp)
              rw [hmk_eq, map_sub, map_sum]
              have hq_eq : ∀ r : Fin (d_block m),
                  q_L (k + 1) (c r • ⟨X_fun (ePart.symm (Sum.inl r)).val, hX_inl_mem r⟩) =
                    c r • π_map (k + 1) (a_block m r) := fun r ↦ by
                rw [map_smul]
                refine congrArg (c r • ·) ?_
                have hsub_eq :
                    (⟨X_fun (ePart.symm (Sum.inl r)).val, hX_inl_mem r⟩ : L_sub (k + 1)) =
                      ⟨log (a_block m r).val,
                        (mem_lowerCentralFiltration_iff_log_mem hleft hright (k + 1) _).mp
                          (a_block m r).property⟩ :=
                  Subtype.ext (hX_inl r)
                dsimp only [π_map]
                rw [hsub_eq]
              have hsum_q :
                  (∑ r : Fin (d_block m),
                    q_L (k + 1) (c r • ⟨X_fun (ePart.symm (Sum.inl r)).val, hX_inl_mem r⟩)) =
                    q_L (k + 1) ⟨v, hv⟩ :=
                (Finset.sum_congr rfl fun r _ ↦ hq_eq r).trans hc.symm
              rw [hsum_q, sub_self]
            rw [ih_span] at hdiff_mem
            have hle_span : Submodule.span ℝ (X_fun '' {j : Fin d | cut (k + 1) ≤ j.val}) ≤
                Submodule.span ℝ (X_fun '' {j : Fin d | cut k ≤ j.val}) :=
              Submodule.span_mono (Set.image_mono fun j hj ↦
                le_trans (hcut_mono (Nat.le_succ k)) hj)
            have hsum_mem : (∑ r : Fin (d_block m), c r • X_fun (ePart.symm (Sum.inl r)).val) ∈
                Submodule.span ℝ (X_fun '' {j : Fin d | cut k ≤ j.val}) :=
              Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
                (Submodule.subset_span ⟨(ePart.symm (Sum.inl r)).val,
                  (ePart.symm (Sum.inl r)).property, rfl⟩)
            have hv_add := Submodule.add_mem _ (hle_span hdiff_mem) hsum_mem
            simpa [sub_add_cancel] using hv_add
          · rw [Submodule.span_le]
            rintro _ ⟨j, hj, rfl⟩
            rcases hsum : ePart ⟨j, hj⟩ with r | p
            · have hje : (⟨j, hj⟩ : {j : Fin d // cut k ≤ j.val}) = ePart.symm (Sum.inl r) := by
                rw [← hsum, ePart.symm_apply_apply]
              rw [congrArg (fun t ↦ X_fun t.val) hje]
              exact hX_inl_mem r
            · have hje : (⟨j, hj⟩ : {j : Fin d // cut k ≤ j.val}) = ePart.symm (Sum.inr p) := by
                rw [← hsum, ePart.symm_apply_apply]
              rw [congrArg (fun t ↦ X_fun t.val) hje]
              exact hL_le (hX_inr_mem p)
        · rw [Fintype.linearIndependent_iff]
          intro c hc p
          have hc' : ∑ u : Fin (d_block m) ⊕ {j : Fin d // cut (k + 1) ≤ j.val},
              c (ePart.symm u) • X_fun (ePart.symm u).val = 0 := by
            rw [← hc]
            exact Fintype.sum_equiv ePart.symm _ _ fun _ ↦ rfl
          rw [Fintype.sum_sum_type] at hc'
          have hmem1 : ∑ r : Fin (d_block m),
              c (ePart.symm (Sum.inl r)) • X_fun (ePart.symm (Sum.inl r)).val ∈ L_sub (k + 1) :=
            Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (hX_inl_mem r)
          have hmem2 : ∑ q : {j : Fin d // cut (k + 1) ≤ j.val},
              c (ePart.symm (Sum.inr q)) • X_fun q.val ∈ L_sub (k + 1 + 1) :=
            Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (hX_inr_mem q)
          have hq0 : q_L (k + 1) ⟨∑ r : Fin (d_block m),
              c (ePart.symm (Sum.inl r)) • X_fun (ePart.symm (Sum.inl r)).val, hmem1⟩ = 0 := by
            have heq : (⟨∑ r : Fin (d_block m),
                c (ePart.symm (Sum.inl r)) • X_fun (ePart.symm (Sum.inl r)).val,
                  hmem1⟩ : L_sub (k + 1)) =
                -⟨∑ q : {j : Fin d // cut (k + 1) ≤ j.val},
                  c (ePart.symm (Sum.inr q)) • X_fun q.val, hL_le hmem2⟩ :=
              Subtype.ext (eq_neg_of_add_eq_zero_left hc')
            rw [heq, map_neg, neg_eq_zero]
            exact (Submodule.Quotient.mk_eq_zero _).mpr hmem2
          have hq0' : ∑ r : Fin (d_block m),
              c (ePart.symm (Sum.inl r)) • π_map (k + 1) (a_block m r) = 0 := by
            have hq_eq : ∀ r : Fin (d_block m),
                q_L (k + 1) ⟨X_fun (ePart.symm (Sum.inl r)).val, hX_inl_mem r⟩ =
                  π_map (k + 1) (a_block m r) := fun r ↦ by
              dsimp only [π_map]; congr 1; exact Subtype.ext (hX_inl r)
            have hsum_q : q_L (k + 1) ⟨∑ r : Fin (d_block m),
                c (ePart.symm (Sum.inl r)) • X_fun (ePart.symm (Sum.inl r)).val, hmem1⟩ =
                ∑ r : Fin (d_block m),
                  c (ePart.symm (Sum.inl r)) • π_map (k + 1) (a_block m r) := by
              rw [show (⟨∑ r : Fin (d_block m),
                  c (ePart.symm (Sum.inl r)) • X_fun (ePart.symm (Sum.inl r)).val,
                    hmem1⟩ : L_sub (k + 1)) =
                  ∑ r : Fin (d_block m), c (ePart.symm (Sum.inl r)) •
                    ⟨X_fun (ePart.symm (Sum.inl r)).val, hX_inl_mem r⟩ from
                Subtype.ext (by simp)]
              rw [map_sum]
              refine Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, hq_eq r]
            rwa [← hsum_q]
          have hc_inl : ∀ r : Fin (d_block m), c (ePart.symm (Sum.inl r)) = 0 :=
            (Fintype.linearIndependent_iff.mp (ha_li m)) _ hq0'
          have hsum2_0 : ∑ q : {j : Fin d // cut (k + 1) ≤ j.val},
              c (ePart.symm (Sum.inr q)) • X_fun q.val = 0 := by
            have hsum1_0 : ∑ r : Fin (d_block m),
                c (ePart.symm (Sum.inl r)) • X_fun (ePart.symm (Sum.inl r)).val = 0 :=
              Finset.sum_eq_zero fun r _ ↦ by rw [hc_inl r, zero_smul]
            rwa [hsum1_0, zero_add] at hc'
          have hc_inr : ∀ q : {j : Fin d // cut (k + 1) ≤ j.val},
              c (ePart.symm (Sum.inr q)) = 0 :=
            (Fintype.linearIndependent_iff.mp ih_li) _ hsum2_0
          rcases hpu : ePart p with r | q
          · rw [← ePart.symm_apply_apply p, hpu]; exact hc_inl r
          · rw [← ePart.symm_apply_apply p, hpu]; exact hc_inr q
    exact hrec (s - k) (Nat.sub_le s k) k (by omega)
  have hX_0 := htail_ind 0 (Nat.zero_le s)
  have hX_span : Submodule.span ℝ (Set.range X_fun) = ⊤ := by
    have h1 := hX_0.1
    rw [hcut_zero] at h1
    have hset : ({j : Fin d | 0 ≤ j.val} : Set (Fin d)) = Set.univ := by ext j; simp
    rw [hset, Set.image_univ] at h1
    rw [← h1]
    dsimp only [L_sub, lcSub]
    rw [_root_.LieAlgebra.lowerCentralFiltration_one]
    rfl
  have hX_li : LinearIndependent ℝ X_fun := by
    let e0 : Fin d ≃ {j : Fin d // cut 0 ≤ j.val} :=
      ⟨fun j ↦ ⟨j, by rw [hcut_zero]; exact Nat.zero_le _⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hcomp : (fun p : {j : Fin d // cut 0 ≤ j.val} ↦ X_fun p.val) ∘ e0 = X_fun :=
      funext fun _ ↦ rfl
    rw [← hcomp]
    exact hX_0.2.comp e0 e0.injective
  let X : Module.Basis (Fin d) ℝ 𝔤 := Module.Basis.mk hX_li (le_of_eq hX_span.symm)
  have hX_apply : ∀ j : Fin d, X j = X_fun j := fun j ↦ congrFun (Module.Basis.coe_mk hX_li _) j
  refine ⟨X, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    rcases eq_or_ne i 0 with rfl | hi0
    · refine ⟨⟨0, Nat.zero_lt_succ d⟩, ?_⟩
      change QuotientGroup.malcevTailSpan X 0 = L_sub 0
      rw [QuotientGroup.malcevTailSpan_def]
      have h0 : L_sub 0 = (⊤ : Submodule ℝ 𝔤) := by
        dsimp only [L_sub, lcSub]; rw [_root_.LieAlgebra.lowerCentralFiltration_zero]; rfl
      rw [h0]
      symm
      rw [← hX_span]
      congr 1
      ext v
      simp only [Set.mem_range, hX_apply]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, Nat.zero_le _, hj.symm⟩, fun ⟨j, _, hj⟩ ↦ ⟨j, hj.symm⟩⟩
    · rcases le_or_gt i s with his | hsi
      · refine ⟨⟨cut (i - 1), Nat.lt_succ_of_le (hcut_le_d (i - 1) (by omega))⟩, ?_⟩
        have htail := (htail_ind (i - 1) (by omega)).1
        rw [show i - 1 + 1 = i by omega] at htail
        change QuotientGroup.malcevTailSpan X (cut (i - 1)) = L_sub i
        rw [htail, QuotientGroup.malcevTailSpan_def]
        congr 1
        ext v
        simp only [Set.mem_image, Set.mem_ofPred_eq, hX_apply]
        exact ⟨fun ⟨j, hj, hv⟩ ↦ ⟨j, hj, hv.symm⟩,
          fun ⟨j, hj, hv⟩ ↦ ⟨j, hj, hv.symm⟩⟩
      · refine ⟨⟨d, Nat.lt_succ_self d⟩, ?_⟩
        have hi_bot : L_sub i = ⊥ :=
          eq_bot_iff.mpr (hbot ▸ LieAlgebra.antitone_lowerCentralFiltration ℝ 𝔤 hsi)
        have hemp : {v : 𝔤 | ∃ r : Fin d, d ≤ r.val ∧ v = X r} = ∅ := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
            not_and]; intro r hr _; exact absurd r.isLt (not_lt.mpr hr)
        change QuotientGroup.malcevTailSpan X d = L_sub i
        rw [hi_bot, QuotientGroup.malcevTailSpan_def, hemp, Submodule.span_empty]
  · ext g
    have hpow_z : ∀ (j : Fin d) (z : ℤ),
        lieExp (I := 𝓡 d) ((z : ℝ) • X j) = a_all j ^ z := fun j z ↦ by
      have h1 : lieExp (I := 𝓡 d) (X j) = a_all j := by
        rw [hX_apply]; exact hright (a_all j)
      induction z using Int.induction_on with
      | zero => simp
      | succ _ ih =>
        rw [Int.cast_add, Int.cast_one, lieExp_add_smul, one_smul, ih, zpow_add_one]
        congr 1
      | pred _ ih =>
        rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg, lieExp_add_smul, neg_one_smul,
          lieExp_neg, ih, zpow_sub_one, h1]
    simp only [SetLike.mem_coe, Set.mem_image, Set.mem_range]
    constructor
    · intro hgN
      have hdown : ∀ d' : ℕ, d' ≤ s → ∀ k : ℕ, k = s - d' →
          ∀ g : Group.lowerCentralFiltration G (k + 1), g.val ∈ N →
            ∃ t : Fin (d - cut k) → ℤ,
              g.val = (List.ofFn fun p : Fin (d - cut k) ↦
                a_all ⟨cut k + p.val, by omega⟩ ^ t p).prod := by
        intro d'
        induction d' with
        | zero =>
          intro _ k hk_eq g _
          have hks : k = s := by omega
          subst hks
          have hg1 : g.val = 1 := by
            let x : G := g.val
            have hg_mem : x ∈ Group.lowerCentralFiltration G (s + 1) := g.property
            rw [hGs_bot, Subgroup.mem_bot] at hg_mem
            exact hg_mem
          refine ⟨0, ?_⟩
          rw [hg1]
          symm
          apply List.prod_eq_one
          intro x hx
          obtain ⟨p, -, _⟩ := List.mem_ofFn.mp hx
          have hp_lt : p.val < d - cut s := p.isLt
          have hzero : d - cut s = 0 := by rw [hcut_s, Nat.sub_self]
          omega
        | succ d' ih =>
          intro hd' k hk_eq g hgN'
          have hks : k < s := by omega
          have hk1_eq : k + 1 = s - d' := by omega
          let m : Fin s := ⟨k, hks⟩
          obtain ⟨c, hc⟩ := ha_int m g hgN'
          let g₀ : Group.lowerCentralFiltration G (k + 1) :=
            (List.ofFn fun r : Fin (d_block m) ↦ a_block m r ^ c r).prod
          have hπ_g₀ : π_map (k + 1) g₀ = π_map (k + 1) g := by
            rw [hc]
            dsimp only [g₀]
            rw [hom_list_prod_eq_sum (π_map (k + 1)) (hπ_add (k + 1)) (hπ_one (k + 1)),
              List.map_ofFn, List.sum_ofFn]
            exact Finset.sum_congr rfl fun r _ ↦
              hom_zpow_eq_zsmul (π_map (k + 1)) (hπ_add (k + 1)) (hπ_one (k + 1))
                (a_block m r) (c r)
          have hker_g : (g₀⁻¹ * g).val ∈ Group.lowerCentralFiltration G (k + 2) := by
            rw [← hπ_ker (k + 1) (g₀⁻¹ * g)]
            have h : π_map (k + 1) (g₀ * (g₀⁻¹ * g)) =
                π_map (k + 1) g₀ + π_map (k + 1) (g₀⁻¹ * g) :=
              hπ_add (k + 1) g₀ (g₀⁻¹ * g)
            rw [mul_inv_cancel_left, ← hπ_g₀] at h
            exact (add_left_cancel ((add_zero (π_map (k + 1) g₀)).trans h)).symm
          have hcoe : g₀.val =
              (List.ofFn fun r : Fin (d_block m) ↦ (a_block m r).val ^ c r).prod := by
            dsimp only [g₀]
            change ((Group.lowerCentralFiltration G (k + 1)).subtype _) = _
            rw [map_list_prod, List.map_ofFn]
            rfl
          have hg₀_N : g₀.val ∈ N := by
            rw [hcoe]
            exact Subgroup.list_prod_mem N fun u hu ↦ by
              obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hu
              exact zpow_mem (ha_memN m r) (c r)
          have hrest_N : (g₀⁻¹ * g).val ∈ N := N.mul_mem (N.inv_mem hg₀_N) hgN'
          obtain ⟨t', ht'⟩ := ih (Nat.le_of_lt hd') (k + 1) hk1_eq
            ⟨(g₀⁻¹ * g).val, hker_g⟩ hrest_N
          have hsplit_len : d - cut k = d_block m + (d - cut (k + 1)) := by
            have h1 := hcut_succ k hks
            change cut (k + 1) = cut k + d_block m at h1
            have h2 := hcut_le_d (k + 1) hks
            omega
          let t : Fin (d - cut k) → ℤ := fun p ↦
            if hp : p.val < d_block m then c ⟨p.val, hp⟩
            else t' ⟨p.val - d_block m, by omega⟩
          refine ⟨t, ?_⟩
          have hg_mul : g.val = g₀.val * (g₀⁻¹ * g).val := by
            change g.val = g₀.val * (g₀.val⁻¹ * g.val)
            group
          rw [hg_mul, ht']
          have hfn2 : (fun r : Fin (d_block m) ↦ (a_block m r).val ^ c r) =
              fun r : Fin (d_block m) ↦
                a_all ⟨cut k + r.val, by
                  have h1 := hcut_succ k hks
                  change cut (k + 1) = cut k + d_block m at h1
                  have h2 := hcut_le_d (k + 1) hks; omega⟩ ^ c r :=
            funext fun r ↦ congrArg (· ^ c r)
              ((ha_all_eval m r).symm.trans (congrArg a_all (Fin.ext rfl)))
          have hg₀_val : g₀.val =
              (List.ofFn fun r : Fin (d_block m) ↦
                a_all ⟨cut k + r.val, by
                  have h1 := hcut_succ k hks
                  change cut (k + 1) = cut k + d_block m at h1
                  have h2 := hcut_le_d (k + 1) hks; omega⟩ ^ c r).prod := by
            rw [hcoe, hfn2]
          rw [hg₀_val]
          have hlist_eq : (List.ofFn fun p : Fin (d - cut k) ↦
                a_all ⟨cut k + p.val, by omega⟩ ^ t p) =
              (List.ofFn fun r : Fin (d_block m) ↦
                a_all ⟨cut k + r.val, by
                  have h1 := hcut_succ k hks
                  change cut (k + 1) = cut k + d_block m at h1
                  have h2 := hcut_le_d (k + 1) hks; omega⟩ ^ c r) ++
              (List.ofFn fun q : Fin (d - cut (k + 1)) ↦
                a_all ⟨cut (k + 1) + q.val, by omega⟩ ^ t' q) := by
            rw [list_ofFn_split hsplit_len]
            congr 1
            · refine congrArg List.ofFn (funext fun r ↦ ?_)
              have hval_c : t ⟨r.val, by omega⟩ = c r := by
                change (if hp : r.val < d_block m then c ⟨r.val, hp⟩
                  else t' ⟨r.val - d_block m, by omega⟩) = c r
                simp only [r.isLt, ↓reduceDIte]
              rw [hval_c]
            · refine congrArg List.ofFn (funext fun q ↦ ?_)
              have hnot : ¬ (d_block m + q.val < d_block m) := by omega
              have hval_t : t ⟨d_block m + q.val, by omega⟩ = t' q := by
                change (if hp : d_block m + q.val < d_block m then c ⟨d_block m + q.val, hp⟩
                  else t' ⟨(d_block m + q.val) - d_block m, by omega⟩) = t' q
                simp only [hnot, ↓reduceDIte]
                exact congrArg t' (Fin.ext (Nat.add_sub_cancel_left _ _))
              have h1 := hcut_succ k hks
              change cut (k + 1) = cut k + d_block m at h1
              have hidx : (⟨cut k + (d_block m + q.val), by omega⟩ : Fin d) =
                  ⟨cut (k + 1) + q.val, by omega⟩ :=
                Fin.ext (show cut k + (d_block m + q.val) = cut (k + 1) + q.val by omega)
              rw [hval_t, hidx]
          rw [hlist_eq, List.prod_append]
      have hgG1 : g ∈ Group.lowerCentralFiltration G 1 := by
        rw [Group.lowerCentralFiltration_one]; trivial
      obtain ⟨t, ht⟩ := hdown s le_rfl 0 (Nat.sub_self s).symm ⟨g, hgG1⟩ hgN
      change g = _ at ht
      let t_fin : Fin d → ℤ := fun j ↦ t ⟨j.val, by rw [hcut_zero, Nat.sub_zero]; exact j.isLt⟩
      refine ⟨fun j ↦ (t_fin j : ℝ), ⟨t_fin, rfl⟩, ?_⟩
      rw [QuotientGroup.malcevCoordInv_def, ht]
      congr 1
      refine List.ext_get (by simp [hcut_zero]) fun j hj₁ hj₂ ↦ ?_
      have hjd : j < d := by simpa using hj₁
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      rw [hpow_z ⟨j, hjd⟩ (t_fin ⟨j, hjd⟩)]
      congr 2
      ext; simp [hcut_zero]
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      rw [QuotientGroup.malcevCoordInv_def]
      refine Subgroup.list_prod_mem N fun u hu ↦ ?_
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
      rw [hpow_z j (k j)]
      exact zpow_mem (ha_all_memN j) (k j)

end MalcevBasis

end LieGroup

end PaperLib
