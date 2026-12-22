module

public import PaperLib.Topology.Metrizable.CardinalInvariants
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cardinality of Real Banach Spaces via Topological Density

This module establishes the fundamental identity `#X = d(X) ^ ℵ₀` relating the cardinality `#X`
of a real Banach space `X` to its topological density `TopologicalSpace.topologicalDensity X`,
together with the lower bound `ℵ₀ ≤ d(X)` for nontrivial real normed spaces, the upper bound
`#X ≤ d(X) ^ ℵ₀` for arbitrary metric spaces, the resulting cardinality invariance under equal
topological density, and concrete witnesses on `ℝ` and `Fin 0 → ℝ`.

## Main declarations

* `TopologicalSpace.aleph0_le_topologicalDensity_of_normedSpace`: every nontrivial real normed
  space has topological density at least `ℵ₀`.
* `TopologicalSpace.card_le_topologicalDensity_pow_aleph0`: every metric space `X` satisfies
  `#X ≤ (topologicalDensity X) ^ ℵ₀`.
* `TopologicalSpace.topologicalDensity_eq_one_of_subsingleton`: every nonempty subsingleton
  topological space has topological density `1`.
* `NormedSpace.topologicalDensity_pow_aleph0_le_card`: every nontrivial real Banach space `X`
  satisfies `(TopologicalSpace.topologicalDensity X) ^ ℵ₀ ≤ #X`.
* `NormedSpace.card_eq_topologicalDensity_pow_aleph0`: every real Banach space `X` satisfies
  `#X = (TopologicalSpace.topologicalDensity X) ^ ℵ₀`.
* `NormedSpace.card_eq_of_topologicalDensity_eq`: real Banach spaces with equal topological
  density have equal cardinality.
* `NormedSpace.topologicalDensity_real_eq_aleph0`, `NormedSpace.card_real_eq_continuum`,
  `NormedSpace.topologicalDensity_fin_zero_eq_one`: witnesses on `ℝ` and `Fin 0 → ℝ`.

## References

* S. A. Bogatyi, E. A. Reznichenko, A. A. Tuzhilin, *Surjective Mappings in the Hyers--Ulam
  Theorem and the Gromov--Hausdorff Distance*, arXiv:2512.22776 (2025) (source licensed under
  CC0 1.0).
-/

@[expose] public section

open scoped Cardinal

namespace TopologicalSpace

section MetricAndNormedBounds

open Metric Set

/-- Every nontrivial real normed space `X` has topological density at least `ℵ₀`: `ℝ` embeds into
`X` via scaling a nonzero vector, so `X` is infinite, whereas any finite subset of a `T₁` space is
closed and hence can be dense only if it equals `Set.univ`. -/
theorem aleph0_le_topologicalDensity_of_normedSpace {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X] :
    ℵ₀ ≤ topologicalDensity X := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : X)
  have hinf : Infinite X := Infinite.of_injective (fun t : ℝ ↦ t • x₀) (smul_left_injective ℝ hx₀)
  obtain ⟨D, hDdense, hDcard⟩ := exists_dense_card_eq_topologicalDensity X
  rw [← hDcard]
  by_contra! hlt
  have hDfin : D.Finite := Cardinal.mk_set_lt_aleph0_iff.mp hlt
  have huniv : D = univ := by
    rw [← hDfin.isClosed.closure_eq, hDdense.closure_eq]
  have hfinX : Finite X := finite_univ_iff.mp (huniv ▸ hDfin)
  exact not_finite X

/-- Every metric space `X` satisfies `#X ≤ (topologicalDensity X) ^ ℵ₀`: picking a dense subset
`D` with `#D = topologicalDensity X`, approximating each point at scales `1 / (n + 1)` yields an
injection `X → (ℕ → D)`. -/
theorem card_le_topologicalDensity_pow_aleph0 {X : Type*} [MetricSpace X] :
    #X ≤ (topologicalDensity X) ^ ℵ₀ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp
  · obtain ⟨D, hDdense, hDcard⟩ := exists_dense_card_eq_topologicalDensity X
    have happrox : ∀ (x : X) (n : ℕ), ∃ a : D, dist (a : X) x < 1 / ((n : ℝ) + 1) := by
      intro x n
      obtain ⟨a, haBall, haD⟩ :=
        Metric.dense_iff.mp hDdense x (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨⟨a, haD⟩, by simpa [mem_ball] using haBall⟩
    choose f hf using happrox
    have hfinj : Function.Injective f := by
      intro x y hxy
      refine dist_le_zero.mp ?_
      by_contra! hpos
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hpos)
      have hfx : dist (f x n : X) x < 1 / ((n : ℝ) + 1) := hf x n
      have hfy : dist (f x n : X) y < 1 / ((n : ℝ) + 1) := by
        simpa [hxy] using hf y n
      have htri : dist x y ≤ dist x (f x n : X) + dist (f x n : X) y := dist_triangle _ _ _
      rw [dist_comm x (f x n : X)] at htri
      linarith
    calc
      #X ≤ #(ℕ → D) := Cardinal.mk_le_of_injective hfinj
      _ = #D ^ ℵ₀ := by simp
      _ = (topologicalDensity X) ^ ℵ₀ := by rw [hDcard]

/-- Every nonempty subsingleton topological space `X` has topological density equal to `1`. -/
theorem topologicalDensity_eq_one_of_subsingleton {X : Type*}
    [TopologicalSpace X] [Subsingleton X] [Nonempty X] :
    topologicalDensity X = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    have hdense : Dense ({x₀} : Set X) := by
      have huniv : ({x₀} : Set X) = univ := eq_univ_of_forall fun x ↦ Subsingleton.elim x x₀
      simp [huniv]
    exact (topologicalDensity_le_card_of_dense hdense).trans (by simp)
  · rw [Cardinal.one_le_iff_ne_zero, ne_eq, topologicalDensity_eq_zero_iff]
    exact not_isEmpty_of_nonempty X

end MetricAndNormedBounds

end TopologicalSpace


namespace NormedSpace

section BanachCardinality

open Metric Set

private lemma exists_maximal_separated_closedBall_superset {X : Type*} [NormedAddCommGroup X]
    (T₀ : Set X) (hT₀sub : T₀ ⊆ closedBall (0 : X) 1) (ε : ℝ)
    (hT₀sep : T₀.Pairwise (fun a b ↦ ε ≤ dist a b)) :
    ∃ T : Set X,
      T₀ ⊆ T ∧
      T ⊆ closedBall (0 : X) 1 ∧
      T.Pairwise (fun a b ↦ ε ≤ dist a b) ∧
      (0 < ε → ∀ b ∈ closedBall (0 : X) 1, ∃ s ∈ T, dist b s < ε) := by
  let C : Set (Set X) :=
    {T : Set X | T₀ ⊆ T ∧ T ⊆ closedBall (0 : X) 1 ∧ T.Pairwise (fun a b ↦ ε ≤ dist a b)}
  have hT₀C : T₀ ∈ C := ⟨Subset.rfl, hT₀sub, hT₀sep⟩
  have hzorn : ∃ T, T₀ ⊆ T ∧ Maximal (· ∈ C) T := by
    refine zorn_subset_nonempty C ?_ T₀ hT₀C
    rintro c hcS hchain ⟨T₁, hT₁c⟩
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun T hT ↦ subset_sUnion_of_mem hT⟩
    · exact (hcS hT₁c).1.trans (subset_sUnion_of_mem hT₁c)
    · exact sUnion_subset fun T hT ↦ (hcS hT).2.1
    · rintro a ⟨T₁, hT₁, ha₁⟩ b ⟨T₂, hT₂, hb₂⟩ hab
      rcases hchain.total hT₁ hT₂ with hle | hle
      · exact (hcS hT₂).2.2 (hle ha₁) hb₂ hab
      · exact (hcS hT₁).2.2 ha₁ (hle hb₂) hab
  obtain ⟨T, -, hTmax⟩ := hzorn
  refine ⟨T, hTmax.prop.1, hTmax.prop.2.1, hTmax.prop.2.2, fun hε b hb ↦ ?_⟩
  by_contra! hfar
  have hinsC : insert b T ∈ C := by
    refine ⟨hTmax.prop.1.trans (subset_insert b T), insert_subset hb hTmax.prop.2.1, ?_⟩
    rw [pairwise_insert]
    refine ⟨hTmax.prop.2.2, fun s hs _ ↦ ⟨hfar s hs, ?_⟩⟩
    rw [dist_comm]
    exact hfar s hs
  have hbT : b ∈ T := hTmax.le_of_ge hinsC (subset_insert b T) (mem_insert b T)
  exact not_lt_of_ge (hfar b hbT) (by simpa using hε)

private lemma sepStep_exists {X : Type*} [NormedAddCommGroup X] (n : ℕ)
    (T : {T : Set X //
      T ⊆ closedBall (0 : X) 1 ∧
      T.Pairwise (fun a b ↦ 1 / ((n : ℝ) + 1) ≤ dist a b)}) :
    ∃ T' : Set X,
      T.val ⊆ T' ∧
      T' ⊆ closedBall (0 : X) 1 ∧
      T'.Pairwise (fun a b ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ dist a b) ∧
      ∀ b ∈ closedBall (0 : X) 1, ∃ s ∈ T', dist b s < 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
  have hsep_next : T.val.Pairwise (fun a b ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ dist a b) := by
    refine T.property.2.mono' fun a b hab ↦ le_trans ?_ hab
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      linarith
    exact one_div_le_one_div_of_le hpos hle
  obtain ⟨T', hsub, hball, hsep, hnear⟩ :=
    exists_maximal_separated_closedBall_superset T.val T.property.1 (1 / (((n + 1 : ℕ) : ℝ) +
        1)) hsep_next
  exact ⟨T', hsub, hball, hsep, hnear (by positivity)⟩

private noncomputable def sepStep {X : Type*} [NormedAddCommGroup X] (n : ℕ)
    (T : {T : Set X //
      T ⊆ closedBall (0 : X) 1 ∧
      T.Pairwise (fun a b ↦ 1 / ((n : ℝ) + 1) ≤ dist a b)}) :
    {T' : Set X //
      T' ⊆ closedBall (0 : X) 1 ∧
      T'.Pairwise (fun a b ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ dist a b)} :=
  let h := (sepStep_exists n T).choose_spec
  ⟨(sepStep_exists n T).choose, h.2.1, h.2.2.1⟩

private noncomputable def sepSeq {X : Type*} [NormedAddCommGroup X] :
    (n : ℕ) →
      {T : Set X //
        T ⊆ closedBall (0 : X) 1 ∧
        T.Pairwise (fun a b ↦ 1 / ((n : ℝ) + 1) ≤ dist a b)}
  | 0 => ⟨{(0 : X)}, by simp, pairwise_singleton _ _⟩
  | n + 1 => sepStep n (sepSeq n)

private lemma sepSeq_subset_succ {X : Type*} [NormedAddCommGroup X] (n : ℕ) :
    (sepSeq (X := X) n).val ⊆ (sepSeq (X := X) (n + 1)).val :=
  (sepStep_exists n (sepSeq (X := X) n)).choose_spec.1

private lemma sepSeq_mono {X : Type*} [NormedAddCommGroup X] {m n : ℕ} (hmn : m ≤ n) :
    (sepSeq (X := X) m).val ⊆ (sepSeq (X := X) n).val := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    exact Subset.rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (sepSeq_subset_succ n)

private lemma zero_mem_sepSeq {X : Type*} [NormedAddCommGroup X] (n : ℕ) :
    (0 : X) ∈ (sepSeq (X := X) n).val := by
  apply sepSeq_mono (Nat.zero_le n)
  simp [sepSeq]

private lemma exists_dist_lt_sepSeq_succ {X : Type*} [NormedAddCommGroup X] (n : ℕ)
    {b : X} (hb : b ∈ closedBall (0 : X) 1) :
    ∃ s ∈ (sepSeq (X := X) (n + 1)).val, dist b s < 1 / ((n : ℝ) + 2) := by
  obtain ⟨s, hs, hdist⟩ := (sepStep_exists n (sepSeq (X := X) n)).choose_spec.2.2.2 b hb
  refine ⟨s, hs, hdist.trans_eq ?_⟩
  push_cast
  ring

private lemma dense_iUnion_smul_sepSeq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Dense (⋃ p : ℕ × ℕ, (fun x : X ↦ ((p.1 : ℝ) + 1) • x) '' (sepSeq (X := X) p.2).val) := by
  rw [Metric.dense_iff]
  intro x r hr
  obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
  have hm1 : ‖x‖ ≤ (m : ℝ) + 1 := hm.trans (by linarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let b : X := ((m : ℝ) + 1)⁻¹ • x
  have hb : b ∈ closedBall (0 : X) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le),
      inv_mul_le_iff₀ hm_pos, mul_one]
    exact hm1
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hr hm_pos)
  obtain ⟨s, hs, hdist⟩ := exists_dist_lt_sepSeq_succ k hb
  refine ⟨((m : ℝ) + 1) • s, ?_, mem_iUnion.mpr ⟨(m, k + 1), mem_image_of_mem _ hs⟩⟩
  rw [mem_ball, dist_comm]
  have hxb : x = ((m : ℝ) + 1) • b := by
    simp [b, smul_smul, mul_inv_cancel₀ hm_pos.ne']
  calc
    dist x (((m : ℝ) + 1) • s) = ‖((m : ℝ) + 1) • b - ((m : ℝ) + 1) • s‖ := by
      rw [← hxb, dist_eq_norm]
    _ = ((m : ℝ) + 1) * dist b s := by
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hm_pos.le, dist_eq_norm]
    _ < ((m : ℝ) + 1) * (1 / ((k : ℝ) + 2)) := mul_lt_mul_of_pos_left hdist hm_pos
    _ ≤ ((m : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := by
      gcongr
      linarith
    _ < ((m : ℝ) + 1) * (r / ((m : ℝ) + 1)) := mul_lt_mul_of_pos_left hk hm_pos
    _ = r := mul_div_cancel₀ r hm_pos.ne'

private lemma two_le_card_sepSeq_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] :
    2 ≤ #((sepSeq (X := X) 1).val) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  let u : X := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hv]
  have hu_ball : u ∈ closedBall (0 : X) 1 := by simp [hu]
  obtain ⟨y, hy1, hdist⟩ := exists_dist_lt_sepSeq_succ 0 hu_ball
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [dist_zero_right, hu] at hdist
    norm_num at hdist
  have h01 : (0 : X) ∈ (sepSeq (X := X) 1).val := zero_mem_sepSeq 1
  have hpair : ({(0 : X), y} : Set X) ⊆ (sepSeq (X := X) 1).val := by
    rintro z (rfl | rfl)
    · exact h01
    · exact hy1
  have hcard_pair : #({(0 : X), y} : Set X) = 2 := by
    rw [Cardinal.mk_insert (fun h ↦ hy0 (mem_singleton_iff.mp h).symm), Cardinal.mk_singleton]
    norm_num
  exact hcard_pair ▸ Cardinal.mk_le_mk_of_subset hpair

private lemma aleph0_le_iSup_card_sepSeq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] :
    ℵ₀ ≤ ⨆ n : ℕ, #((sepSeq (X := X) n).val) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  let u : X := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hv]
  have hbdd : BddAbove (range fun n : ℕ ↦ #((sepSeq (X := X) n).val)) := by
    refine ⟨#X, ?_⟩
    rintro κ ⟨n, rfl⟩
    exact Cardinal.mk_set_le _
  rw [Cardinal.aleph0_le]
  intro N
  let M : ℕ := 2 * N + 1
  let x : Fin N → X := fun k ↦ ((k : ℝ) / ((N : ℝ) + 1)) • u
  have hx_ball : ∀ k : Fin N, x k ∈ closedBall (0 : X) 1 := by
    intro k
    have hk_nonneg : 0 ≤ (k : ℝ) / ((N : ℝ) + 1) := by positivity
    have hk_le : (k : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact le_trans (Nat.cast_le.mpr k.isLt.le) (by linarith)
    simpa [x, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hk_nonneg, hu] using hk_le
  have hchoose : ∀ k : Fin N,
      ∃ s : (sepSeq (X := X) (M + 1)).val, dist (x k) (s : X) < 1 / ((M : ℝ) + 2) := by
    intro k
    obtain ⟨s, hs, hdist⟩ := exists_dist_lt_sepSeq_succ M (hx_ball k)
    exact ⟨⟨s, hs⟩, hdist⟩
  choose f hf using hchoose
  have hfinj : Function.Injective f := by
    intro j k hjk
    by_contra hne
    have hval_ne : j.val ≠ k.val := fun h ↦ hne (Fin.ext h)
    have hdiff_ge : (1 : ℝ) ≤ |(j : ℝ) - k| := by
      have : (1 : ℤ) ≤ |(j.val : ℤ) - k.val| :=
        Int.one_le_abs (sub_ne_zero.mpr (mod_cast hval_ne))
      exact_mod_cast this
    have hdist_jk : 1 / ((N : ℝ) + 1) ≤ dist (x j) (x k) := by
      have hsub : x j - x k = (((j : ℝ) - k) / ((N : ℝ) + 1)) • u := by
        simp only [x]
        rw [← sub_smul]
        ring_nf
      rw [dist_eq_norm, hsub, norm_smul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1), hu, mul_one]
      exact div_le_div_of_nonneg_right hdiff_ge (by positivity)
    have htri : dist (x j) (x k) < 2 / ((M : ℝ) + 2) := by
      have h1 : dist (x j) (f j : X) < 1 / ((M : ℝ) + 2) := hf j
      have h2 : dist (f j : X) (x k) < 1 / ((M : ℝ) + 2) := by
        rw [hjk, dist_comm]
        exact hf k
      calc
        dist (x j) (x k) ≤ dist (x j) (f j : X) + dist (f j : X) (x k) := dist_triangle _ _ _
        _ < 1 / ((M : ℝ) + 2) + 1 / ((M : ℝ) + 2) := add_lt_add h1 h2
        _ = 2 / ((M : ℝ) + 2) := by ring
    have hbound : 2 / ((M : ℝ) + 2) < 1 / ((N : ℝ) + 1) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hM : (M : ℝ) = 2 * (N : ℝ) + 1 := by push_cast [M]; ring
      linarith
    linarith
  have hN_le : (N : Cardinal) ≤ #((sepSeq (X := X) (M + 1)).val) := by
    simpa using Cardinal.lift_mk_le_lift_mk_of_injective hfinj
  exact hN_le.trans (le_ciSup hbdd (M + 1))

private lemma iSup_pow_aleph0_le_prod.{u} {X : Type u} (S : ℕ → Set X)
    (hmono : ∀ {m n : ℕ}, m ≤ n → S m ⊆ S n)
    (h0 : (S 0).Nonempty) (h1 : 2 ≤ #(S 1)) :
    (⨆ n : ℕ, #(S n)) ^ ℵ₀ ≤ Cardinal.prod (fun n : ℕ ↦ #(S n)) := by
  let P : Cardinal.{u} := Cardinal.prod (fun n : ℕ ↦ #(S n))
  have hP_eq : P = #(∀ n : ℕ, S n) := (Cardinal.mk_pi _).symm
  have hcont_le_P : Cardinal.continuum ≤ P := by
    let ψ : (ℕ → S 1) → (∀ n : ℕ, S n) := fun g n ↦ match n with
      | 0 => ⟨h0.some, h0.some_mem⟩
      | n + 1 => ⟨(g n).val, hmono (Nat.succ_pos n) (g n).property⟩
    have hψ_inj : Function.Injective ψ := by
      intro g₁ g₂ h
      ext n
      simpa [ψ] using congr_arg Subtype.val (congr_fun h (n + 1))
    calc
      Cardinal.continuum = (2 : Cardinal.{u}) ^ ℵ₀ := (Cardinal.two_power_aleph0).symm
      _ ≤ #(S 1) ^ ℵ₀ := Cardinal.power_le_power_right h1
      _ = #(ℕ → S 1) := by simp
      _ ≤ #(∀ n : ℕ, S n) := Cardinal.mk_le_of_injective hψ_inj
      _ = P := hP_eq.symm
  have haleph0_le_P : ℵ₀ ≤ P := Cardinal.aleph0_le_continuum.trans hcont_le_P
  have hiSup_le_sum : ⨆ n : ℕ, #(S n) ≤ Cardinal.sum (fun n : ℕ ↦ #(S n)) := by
    simpa using Cardinal.lift_iSup_le_sum (fun n : ℕ ↦ #(S n))
  have hequiv : (ℕ → Σ n : ℕ, S n) ≃ Σ m : ℕ → ℕ, ∀ k : ℕ, S (m k) :=
    { toFun := fun f ↦ ⟨fun k ↦ (f k).1, fun k ↦ (f k).2⟩
      invFun := fun p k ↦ ⟨p.1 k, p.2 k⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfib_le : ∀ m : ℕ → ℕ, #(∀ k : ℕ, S (m k)) ≤ P := by
    intro m
    rw [hP_eq]
    let Φ : (∀ k : ℕ, S (m k)) → (∀ n : ℕ, S n) := fun g n ↦
      if h : n.unpair.1 = m n.unpair.2 then
        ⟨(g n.unpair.2).val, hmono (h ▸ Nat.unpair_left_le n) (g n.unpair.2).property⟩
      else
        ⟨h0.some, hmono (Nat.zero_le n) h0.some_mem⟩
    have hΦ_inj : Function.Injective Φ := by
      intro g₁ g₂ h
      ext k
      let n : ℕ := Nat.pair (m k) k
      have hn1 : n.unpair.1 = m k := by simp [n]
      have hn2 : n.unpair.2 = k := by simp [n]
      have hcond : n.unpair.1 = m n.unpair.2 := by rw [hn1, hn2]
      have hval := congr_arg Subtype.val (congr_fun h n)
      simp only [Φ, hcond, ↓reduceDIte] at hval
      rw [hn2] at hval
      exact hval
    exact Cardinal.mk_le_of_injective hΦ_inj
  calc
    (⨆ n : ℕ, #(S n)) ^ ℵ₀ ≤ (Cardinal.sum fun n : ℕ ↦ #(S n)) ^ ℵ₀ :=
      Cardinal.power_le_power_right hiSup_le_sum
    _ = #(ℕ → Σ n : ℕ, S n) := by simp
    _ = #(Σ m : ℕ → ℕ, ∀ k : ℕ, S (m k)) := hequiv.cardinal_eq
    _ = Cardinal.sum (fun m : ℕ → ℕ ↦ #(∀ k : ℕ, S (m k))) := Cardinal.mk_sigma _
    _ ≤ Cardinal.lift.{u} #(ℕ → ℕ) * ⨆ m : ℕ → ℕ, #(∀ k : ℕ, S (m k)) :=
      Cardinal.sum_le_lift_mk_mul_iSup _
    _ = Cardinal.continuum * ⨆ m : ℕ → ℕ, #(∀ k : ℕ, S (m k)) := by simp
    _ ≤ P * P := mul_le_mul' hcont_le_P (ciSup_le' hfib_le)
    _ = P := Cardinal.mul_eq_self haleph0_le_P

private noncomputable def sepWeight (n : ℕ) : ℝ :=
  (5⁻¹ : ℝ) ^ n / (Nat.factorial (n + 1) : ℝ)

private lemma sepWeight_pos (n : ℕ) : 0 < sepWeight n := by
  dsimp [sepWeight]
  positivity

private lemma sepWeight_le_pow (n : ℕ) : sepWeight n ≤ (5⁻¹ : ℝ) ^ n := by
  have hfac : (1 : ℝ) ≤ (Nat.factorial (n + 1) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.factorial_pos (n + 1))
  exact div_le_self (by positivity) hfac

private lemma sepWeight_ratio (n₀ j : ℕ) :
    sepWeight (n₀ + (j + 1)) ≤ (sepWeight n₀ / ((n₀ : ℝ) + 1)) * (5⁻¹ : ℝ) ^ (j + 1) := by
  have hfac_mono : (n₀ + 2).factorial ≤ (n₀ + (j + 1) + 1).factorial :=
    Nat.factorial_le (by omega)
  have hfac_split : (n₀ + 1) * (n₀ + 1).factorial ≤ (n₀ + (j + 1) + 1).factorial := by
    have h1 : (n₀ + 1) * (n₀ + 1).factorial ≤ (n₀ + 2) * (n₀ + 1).factorial :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (n₀ + 2) * (n₀ + 1).factorial = (n₀ + 2).factorial :=
      (Nat.factorial_succ (n₀ + 1)).symm
    exact h1.trans (h2.symm ▸ hfac_mono)
  have hfac_real :
      ((n₀ : ℝ) + 1) * ((n₀ + 1).factorial : ℝ) ≤ ((n₀ + (j + 1) + 1).factorial : ℝ) := by
    exact_mod_cast hfac_split
  have hpow : (5⁻¹ : ℝ) ^ (n₀ + (j + 1)) = (5⁻¹ : ℝ) ^ n₀ * (5⁻¹ : ℝ) ^ (j + 1) := by
    rw [pow_add]
  dsimp [sepWeight]
  rw [hpow]
  calc
    (5⁻¹ : ℝ) ^ n₀ * (5⁻¹ : ℝ) ^ (j + 1) / ((n₀ + (j + 1) + 1).factorial : ℝ)
      ≤ (5⁻¹ : ℝ) ^ n₀ * (5⁻¹ : ℝ) ^ (j + 1) / (((n₀ : ℝ) + 1) * ((n₀ + 1).factorial : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfac_real
    _ = ((5⁻¹ : ℝ) ^ n₀ / ((n₀ + 1).factorial : ℝ) / ((n₀ : ℝ) + 1)) * (5⁻¹ : ℝ) ^ (j + 1) := by
        field_simp

private lemma summable_sepWeight_geom_bound (c : ℝ) :
    Summable fun j : ℕ ↦ c * (5⁻¹ : ℝ) ^ (j + 1) := by
  have hgeom : Summable fun j : ℕ ↦ (5⁻¹ : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom' : Summable fun j : ℕ ↦ (5⁻¹ : ℝ) ^ (j + 1) := by
    simpa [pow_succ'] using hgeom.mul_left (5⁻¹ : ℝ)
  exact hgeom'.mul_left c

private lemma summable_two_mul_sepWeight_tail (n₀ : ℕ) :
    Summable fun j : ℕ ↦ 2 * sepWeight (n₀ + (j + 1)) := by
  refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (by norm_num) (sepWeight_pos _).le)
    (fun j ↦ ?_) (summable_sepWeight_geom_bound (2 * (sepWeight n₀ / ((n₀ : ℝ) + 1))))
  simpa [mul_assoc] using
    mul_le_mul_of_nonneg_left (sepWeight_ratio n₀ j) (by norm_num : (0 : ℝ) ≤ 2)

private lemma tsum_two_mul_sepWeight_tail_le (n₀ : ℕ) :
    (∑' j : ℕ, 2 * sepWeight (n₀ + (j + 1))) ≤ sepWeight n₀ / (2 * ((n₀ : ℝ) + 1)) := by
  have hbound := summable_sepWeight_geom_bound (2 * (sepWeight n₀ / ((n₀ : ℝ) + 1)))
  have hle : (∑' j : ℕ, 2 * sepWeight (n₀ + (j + 1))) ≤
      ∑' j : ℕ, (2 * (sepWeight n₀ / ((n₀ : ℝ) + 1))) * (5⁻¹ : ℝ) ^ (j + 1) :=
    (summable_two_mul_sepWeight_tail n₀).tsum_le_tsum
      (fun j ↦ by nlinarith [sepWeight_ratio n₀ j]) hbound
  have hpow_tsum : (∑' j : ℕ, (5⁻¹ : ℝ) ^ (j + 1)) = 4⁻¹ := by
    have hsum : (∑' j : ℕ, (5⁻¹ : ℝ) ^ j) = (1 - (5⁻¹ : ℝ))⁻¹ :=
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)
    have hshift : (∑' j : ℕ, (5⁻¹ : ℝ) ^ (j + 1)) = (5⁻¹ : ℝ) * ∑' j : ℕ, (5⁻¹ : ℝ) ^ j := by
      simp_rw [pow_succ']
      exact tsum_mul_left
    rw [hshift, hsum]
    norm_num
  have hfactor :
      (∑' j : ℕ, (2 * (sepWeight n₀ / ((n₀ : ℝ) + 1))) * (5⁻¹ : ℝ) ^ (j + 1)) =
        (2 * (sepWeight n₀ / ((n₀ : ℝ) + 1))) * ∑' j : ℕ, (5⁻¹ : ℝ) ^ (j + 1) :=
    tsum_mul_left
  refine hle.trans_eq ?_
  rw [hfactor, hpow_tsum]
  field_simp
  ring

private lemma prod_card_sepSeq_le_card {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    Cardinal.prod (fun n : ℕ ↦ #((sepSeq (X := X) n).val)) ≤ #X := by
  let Φ : (∀ n : ℕ, (sepSeq (X := X) n).val) → X := fun s ↦ ∑' n : ℕ, sepWeight n • (s n : X)
  have hΦ_summable : ∀ s : ∀ n : ℕ, (sepSeq (X := X) n).val,
      Summable fun n : ℕ ↦ sepWeight n • (s n : X) := by
    intro s
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (r := (5⁻¹ : ℝ)) (by norm_num) (by norm_num)) fun n ↦ ?_
    have hmem : (s n : X) ∈ closedBall (0 : X) 1 := (sepSeq (X := X) n).property.1 (s n).property
    rw [mem_closedBall_zero_iff] at hmem
    rw [norm_smul, Real.norm_of_nonneg (sepWeight_pos n).le]
    exact (mul_le_of_le_one_right (sepWeight_pos n).le hmem).trans (sepWeight_le_pow n)
  have hΦ_inj : Function.Injective Φ := by
    classical
    intro s s' hss'
    by_contra hne
    have hex : ∃ n : ℕ, s n ≠ s' n := Function.ne_iff.mp hne
    let n₀ : ℕ := Nat.find hex
    have hn₀ : s n₀ ≠ s' n₀ := Nat.find_spec hex
    have hmin : ∀ m < n₀, s m = s' m := fun m hm ↦ by
      by_contra hmne
      exact Nat.find_min hex hm hmne
    let f : ℕ → X := fun n ↦ sepWeight n • (s n : X) - sepWeight n • (s' n : X)
    have hf_sum : Summable f := (hΦ_summable s).sub (hΦ_summable s')
    have htsum_zero : ∑' n : ℕ, f n = 0 := by
      have hsub : ∑' n : ℕ, f n = Φ s - Φ s' := (hΦ_summable s).tsum_sub (hΦ_summable s')
      rw [hsub, hss', sub_self]
    have hsplit : ∑ n ∈ Finset.range (n₀ + 1), f n + ∑' j : ℕ, f (j + (n₀ + 1)) = 0 := by
      rw [hf_sum.sum_add_tsum_nat_add (n₀ + 1), htsum_zero]
    have hprefix : ∑ n ∈ Finset.range (n₀ + 1), f n = f n₀ := by
      refine Finset.sum_eq_single n₀ ?_ ?_
      · intro m hm hmn₀
        have hlt : m < n₀ := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hmn₀
        simp [f, hmin m hlt]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self n₀)))
    rw [hprefix, add_eq_zero_iff_eq_neg] at hsplit
    have hterm_le : ∀ j : ℕ, ‖f (j + (n₀ + 1))‖ ≤ 2 * sepWeight (n₀ + (j + 1)) := by
      intro j
      have hidx : j + (n₀ + 1) = n₀ + (j + 1) := by omega
      have hs1 : ‖(s (j + (n₀ + 1)) : X)‖ ≤ 1 := by
        simpa [mem_closedBall_zero_iff] using (sepSeq (X :=
            X) (j + (n₀ + 1))).property.1 (s _).property
      have hs2 : ‖(s' (j + (n₀ + 1)) : X)‖ ≤ 1 := by
        simpa [mem_closedBall_zero_iff] using (sepSeq (X :=
            X) (j + (n₀ + 1))).property.1 (s' _).property
      have hnorm_diff : ‖(s (j + (n₀ + 1)) : X) - (s' (j + (n₀ + 1)) : X)‖ ≤ 2 := by
        calc
          ‖(s (j + (n₀ + 1)) : X) - (s' (j + (n₀ + 1)) : X)‖
            ≤ ‖(s (j + (n₀ + 1)) : X)‖ + ‖(s' (j + (n₀ + 1)) : X)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add hs1 hs2
          _ = 2 := by norm_num
      have hfeq : f (j + (n₀ + 1)) =
          sepWeight (j + (n₀ + 1)) • ((s (j + (n₀ + 1)) : X) - (s' (j + (n₀ + 1)) : X)) := by
        simp only [f, smul_sub]
      rw [hfeq, norm_smul, Real.norm_of_nonneg (sepWeight_pos _).le, ← hidx]
      nlinarith [sepWeight_pos (j + (n₀ + 1))]
    have htail_sum := summable_two_mul_sepWeight_tail n₀
    have hnorm_sum : Summable fun j : ℕ ↦ ‖f (j + (n₀ + 1))‖ :=
      Summable.of_nonneg_of_le (fun j ↦ norm_nonneg _) hterm_le htail_sum
    have htail_le : (∑' j : ℕ, ‖f (j + (n₀ + 1))‖) ≤ sepWeight n₀ / (2 * ((n₀ : ℝ) + 1)) :=
      (hnorm_sum.tsum_le_tsum hterm_le htail_sum).trans (tsum_two_mul_sepWeight_tail_le n₀)
    have hupper : ‖f n₀‖ < sepWeight n₀ / ((n₀ : ℝ) + 1) := by
      have hnorm_eq : ‖f n₀‖ = ‖∑' j : ℕ, f (j + (n₀ + 1))‖ := by rw [hsplit, norm_neg]
      have hle_tail : ‖f n₀‖ ≤ sepWeight n₀ / (2 * ((n₀ : ℝ) + 1)) :=
        hnorm_eq ▸ (norm_tsum_le_tsum_norm hnorm_sum).trans htail_le
      have hpos : 0 < sepWeight n₀ / ((n₀ : ℝ) + 1) := div_pos (sepWeight_pos n₀) (by positivity)
      have hhalf : sepWeight n₀ / (2 * ((n₀ : ℝ) + 1)) = (sepWeight n₀ / ((n₀ : ℝ) + 1)) / 2 := by
        field_simp
      linarith
    have hlower : sepWeight n₀ / ((n₀ : ℝ) + 1) ≤ ‖f n₀‖ := by
      have hcoe_ne : (s n₀ : X) ≠ (s' n₀ : X) := Subtype.coe_ne_coe.mpr hn₀
      have hsep := (sepSeq (X := X) n₀).property.2 (s n₀).property (s' n₀).property hcoe_ne
      dsimp only at hsep
      rw [dist_eq_norm] at hsep
      have hfn₀ : f n₀ = sepWeight n₀ • ((s n₀ : X) - (s' n₀ : X)) := by simp [f, smul_sub]
      rw [hfn₀, norm_smul, Real.norm_of_nonneg (sepWeight_pos n₀).le]
      calc
        sepWeight n₀ / ((n₀ : ℝ) + 1) = sepWeight n₀ * (1 / ((n₀ : ℝ) + 1)) := by ring
        _ ≤ sepWeight n₀ * ‖(s n₀ : X) - (s' n₀ : X)‖ :=
          mul_le_mul_of_nonneg_left hsep (sepWeight_pos n₀).le
    exact not_lt_of_ge hlower hupper
  calc
    Cardinal.prod (fun n : ℕ ↦ #((sepSeq (X := X) n).val)) = #(∀ n : ℕ, (sepSeq (X := X) n).val) :=
      (Cardinal.mk_pi _).symm
    _ ≤ #X := Cardinal.mk_le_of_injective hΦ_inj

/-- Every nontrivial real Banach space `X` satisfies
`(TopologicalSpace.topologicalDensity X) ^ ℵ₀ ≤ #X`. -/
theorem topologicalDensity_pow_aleph0_le_card {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [Nontrivial X] :
    (TopologicalSpace.topologicalDensity X) ^ ℵ₀ ≤ #X := by
  let S : ℕ → Set X := fun n ↦ (sepSeq (X := X) n).val
  let D : Set X := ⋃ p : ℕ × ℕ, (fun x : X ↦ ((p.1 : ℝ) + 1) • x) '' S p.2
  have hS_iSup : ℵ₀ ≤ ⨆ n : ℕ, #(S n) := aleph0_le_iSup_card_sepSeq
  have hD_le : #D ≤ ⨆ n : ℕ, #(S n) := by
    have hiU : #D ≤ ℵ₀ * ⨆ p : ℕ × ℕ, #((fun x : X ↦ ((p.1 : ℝ) + 1) • x) '' S p.2) := by
      simpa using Cardinal.mk_iUnion_le_lift
        (fun p : ℕ × ℕ ↦ (fun x : X ↦ ((p.1 : ℝ) + 1) • x) '' S p.2)
    have hsup_le :
        (⨆ p : ℕ × ℕ, #((fun x : X ↦ ((p.1 : ℝ) + 1) • x) '' S p.2)) ≤ ⨆ n : ℕ, #(S n) := by
      refine ciSup_le' fun p ↦ ?_
      have himg : #((fun x : X ↦ ((p.1 : ℝ) + 1) • x) '' S p.2) ≤ #(S p.2) :=
        Cardinal.mk_image_le
      have hbdd : BddAbove (range fun n : ℕ ↦ #(S n)) := by
        refine ⟨#X, ?_⟩
        rintro κ ⟨n, rfl⟩
        exact Cardinal.mk_set_le _
      exact himg.trans (le_ciSup hbdd p.2)
    calc
      #D ≤ ℵ₀ * ⨆ p : ℕ × ℕ, #((fun x : X ↦ ((p.1 : ℝ) + 1) • x) '' S p.2) := hiU
      _ ≤ ℵ₀ * ⨆ n : ℕ, #(S n) := by gcongr
      _ = ⨆ n : ℕ, #(S n) :=
        Cardinal.mul_eq_right hS_iSup hS_iSup Cardinal.aleph0_ne_zero
  have hd_le : TopologicalSpace.topologicalDensity X ≤ ⨆ n : ℕ, #(S n) :=
    (TopologicalSpace.topologicalDensity_le_card_of_dense dense_iUnion_smul_sepSeq).trans hD_le
  have hpow_le : (TopologicalSpace.topologicalDensity X) ^ ℵ₀ ≤ (⨆ n : ℕ, #(S n)) ^ ℵ₀ :=
    Cardinal.power_le_power_right hd_le
  have hprod_le : (⨆ n : ℕ, #(S n)) ^ ℵ₀ ≤ Cardinal.prod (fun n : ℕ ↦ #(S n)) :=
    iSup_pow_aleph0_le_prod S sepSeq_mono ⟨0, zero_mem_sepSeq 0⟩ two_le_card_sepSeq_one
  exact hpow_le.trans (hprod_le.trans prod_card_sepSeq_le_card)

/-- Every real Banach space `X` satisfies
`#X = (TopologicalSpace.topologicalDensity X) ^ ℵ₀`. -/
theorem card_eq_topologicalDensity_pow_aleph0 {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    #X = (TopologicalSpace.topologicalDensity X) ^ ℵ₀ := by
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · rw [TopologicalSpace.topologicalDensity_eq_one_of_subsingleton, Cardinal.one_power,
      Cardinal.mk_eq_one]
  · exact le_antisymm TopologicalSpace.card_le_topologicalDensity_pow_aleph0
      topologicalDensity_pow_aleph0_le_card

/-- Two real Banach spaces `X` and `Y` (in the same universe) with equal topological density have
equal cardinality. -/
theorem card_eq_of_topologicalDensity_eq.{u} {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (h : TopologicalSpace.topologicalDensity X = TopologicalSpace.topologicalDensity Y) :
    #X = #Y := by
  rw [card_eq_topologicalDensity_pow_aleph0 (X := X),
    card_eq_topologicalDensity_pow_aleph0 (X := Y), h]

/-- Two real Banach spaces `X` and `Y` in arbitrary universes with equal lifted topological
density have equal lifted cardinality. -/
theorem card_lift_eq_of_topologicalDensity_eq.{u, v} {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (h : Cardinal.lift.{v} (TopologicalSpace.topologicalDensity X) =
      Cardinal.lift.{u} (TopologicalSpace.topologicalDensity Y)) :
    Cardinal.lift.{v} #X = Cardinal.lift.{u} #Y := by
  rw [card_eq_topologicalDensity_pow_aleph0 (X := X),
    card_eq_topologicalDensity_pow_aleph0 (X := Y)]
  simpa only [Cardinal.lift_power, Cardinal.lift_aleph0] using congrArg (· ^ ℵ₀) h

end BanachCardinality


section Witnesses

/-- The real line `ℝ` has topological density `ℵ₀`. -/
theorem topologicalDensity_real_eq_aleph0 :
    TopologicalSpace.topologicalDensity ℝ = ℵ₀ := by
  refine le_antisymm ?_ (TopologicalSpace.aleph0_le_topologicalDensity_of_normedSpace (X := ℝ))
  obtain ⟨D, hDcnt, hDdense⟩ := TopologicalSpace.exists_countable_dense ℝ
  exact (TopologicalSpace.topologicalDensity_le_card_of_dense hDdense).trans
    (Cardinal.le_aleph0_iff_set_countable.mpr hDcnt)

/-- The real line `ℝ` has cardinality `𝔠`, deduced from `card_eq_topologicalDensity_pow_aleph0`
and `topologicalDensity_real_eq_aleph0`. -/
theorem card_real_eq_continuum : #ℝ = 𝔠 := by
  rw [card_eq_topologicalDensity_pow_aleph0 (X := ℝ), topologicalDensity_real_eq_aleph0,
    Cardinal.aleph0_power_aleph0]

/-- The zero-dimensional real Banach space `Fin 0 → ℝ` has topological density `1`. -/
theorem topologicalDensity_fin_zero_eq_one :
    TopologicalSpace.topologicalDensity (Fin 0 → ℝ) = 1 :=
  TopologicalSpace.topologicalDensity_eq_one_of_subsingleton

end Witnesses

end NormedSpace
