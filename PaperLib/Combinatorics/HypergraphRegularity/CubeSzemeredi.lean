module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.Combinatorics.HypergraphRegularity.SimplexRemoval
import Mathlib.Tactic.Positivity

/-!
# Furstenberg–Katznelson Cube Theorem and 1D Szemerédi via Simplex Removal

This module defines homothetic $k^m$-cubes (`Finset.HasHomotheticCube`) inside finite subsets of
$\mathbb{N}^m$, proves the Furstenberg–Katznelson cube theorem
(`Finset.furstenberg_katznelson_cube`) under standard Lean axioms directly from the Loeb-space
hypergraph simplex removal lemma (`HypergraphRegularity.Loeb.simplex_removal_fin`), and derives
the 1D finitary Szemerédi theorem for all progression lengths $k \ge 1$
(`Nat.szemeredi_arithProg_of_cube`).

## Main declarations

* `Finset.HasHomotheticCube`, `Finset.hasHomotheticCube_def`, `Finset.hasHomotheticCube_iff`,
  `Finset.HasHomotheticCube.mono_subset`, `Finset.HasHomotheticCube.mono_side`,
  `Finset.HasHomotheticCube.of_one`, `Finset.hasHomotheticCube_empty`,
  `Finset.hasHomotheticCube_one_iff_arithProg`: homothetic cube predicate and its basic API.
* `Finset.hasHomotheticCube_full_box`, `Finset.not_hasHomotheticCube_lShape`,
  `Finset.not_hasHomotheticCube_empty_one`: benchmark positive and negative witnesses.
* `Finset.furstenberg_katznelson_cube`: Furstenberg–Katznelson homothetic cube theorem in
  $\mathbb{N}^m$ derived under standard Lean axioms via $(K - 1)$-uniform $K$-simplex removal
  ($K = k^m$).
* `Nat.szemeredi_arithProg_of_cube`: Szemerédi's theorem on `Finset.Icc 1 N` for all $k \ge 1$,
  obtained by specializing `Finset.furstenberg_katznelson_cube` to $m = 1$.

## References

* Vojtech Rödl, Marcelo Sales, *A blurred view of Van der Waerden type theorems*,
  arXiv:2102.04651 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

section HasHomotheticCube

/-- A finite subset $S \subseteq \mathbb{N}^m$ contains a homothetic cube of side length $k$
(with positive dilation $\Delta \ge 1$) if there exist $a \in \mathbb{N}^m$ and $\Delta \ge 1$
such that $(a_0 + \Delta v_0, \dots, a_{m-1} + \Delta v_{m-1}) \in S$ for all
$v \in \{0, \dots, k - 1\}^m$. -/
def HasHomotheticCube (m k : ℕ) (S : Finset (Fin m → ℕ)) : Prop :=
  ∃ (a : Fin m → ℕ) (Δ : ℕ), 1 ≤ Δ ∧ ∀ v : Fin m → Fin k, (fun j ↦ a j + Δ * (v j).val) ∈ S

/-- Unfolding equation for `Finset.HasHomotheticCube`. -/
lemma hasHomotheticCube_def (m k : ℕ) (S : Finset (Fin m → ℕ)) :
    S.HasHomotheticCube m k =
      (∃ (a : Fin m → ℕ) (Δ : ℕ),
        1 ≤ Δ ∧ ∀ v : Fin m → Fin k, (fun j ↦ a j + Δ * (v j).val) ∈ S) := rfl

/-- Characterization of `Finset.HasHomotheticCube`. -/
@[simp, grind =]
lemma hasHomotheticCube_iff (m k : ℕ) (S : Finset (Fin m → ℕ)) :
    S.HasHomotheticCube m k ↔
      ∃ (a : Fin m → ℕ) (Δ : ℕ),
        1 ≤ Δ ∧ ∀ v : Fin m → Fin k, (fun j ↦ a j + Δ * (v j).val) ∈ S := Iff.rfl

/-- Containment of a homothetic cube is monotone under subset inclusion. -/
theorem HasHomotheticCube.mono_subset {m k : ℕ} {S T : Finset (Fin m → ℕ)}
    (hST : S ⊆ T) (hS : S.HasHomotheticCube m k) : T.HasHomotheticCube m k := by
  obtain ⟨a, Δ, hΔ, hv⟩ := hS
  exact ⟨a, Δ, hΔ, fun v ↦ hST (hv v)⟩

/-- Containment of a homothetic cube of side $k_2$ implies containment of one of side
$k_1 \le k_2$. -/
theorem HasHomotheticCube.mono_side {m k₁ k₂ : ℕ} {S : Finset (Fin m → ℕ)}
    (hk : k₁ ≤ k₂) (hS : S.HasHomotheticCube m k₂) : S.HasHomotheticCube m k₁ := by
  obtain ⟨a, Δ, hΔ, hv⟩ := hS
  exact ⟨a, Δ, hΔ, fun v ↦ hv (fun j ↦ Fin.castLE hk (v j))⟩

/-- Every nonempty finset in $\mathbb{N}^m$ contains a side-$1$ homothetic cube. -/
theorem HasHomotheticCube.of_one {m : ℕ} {S : Finset (Fin m → ℕ)}
    (hS : S.Nonempty) : S.HasHomotheticCube m 1 := by
  obtain ⟨a, ha⟩ := hS
  refine ⟨a, 1, le_rfl, fun v ↦ ?_⟩
  have hzero : (fun j ↦ a j + 1 * (v j).val) = a := by
    ext j
    have hv0 : (v j).val = 0 := Nat.lt_one_iff.mp (v j).isLt
    rw [hv0, mul_zero, add_zero]
  rwa [hzero]

/-- For $k \ge 1$, the empty finset contains no side-$k$ homothetic cube. -/
theorem hasHomotheticCube_empty {m k : ℕ} (hk : 1 ≤ k) :
    ¬ (∅ : Finset (Fin m → ℕ)).HasHomotheticCube m k := by
  rintro ⟨_, _, _, hv⟩
  exact Finset.notMem_empty _ (hv fun _ ↦ ⟨0, hk⟩)

/-- In dimension $m = 1$, a side-$k$ homothetic cube in $S \subseteq \mathbb{N}^1$ is equivalent
to a $k$-term arithmetic progression in $S$. -/
theorem hasHomotheticCube_one_iff_arithProg (k : ℕ) (S : Finset (Fin 1 → ℕ)) :
    S.HasHomotheticCube 1 k ↔
      ∃ a Δ : ℕ, 1 ≤ Δ ∧ ∀ t < k, (fun _ : Fin 1 ↦ a + Δ * t) ∈ S := by
  constructor
  · rintro ⟨a, Δ, hΔ, hv⟩
    refine ⟨a 0, Δ, hΔ, fun t ht ↦ ?_⟩
    have heq : (fun j : Fin 1 ↦ a j + Δ * ((fun _ : Fin 1 ↦ (⟨t, ht⟩ : Fin k)) j).val) =
        fun _ : Fin 1 ↦ a 0 + Δ * t := by
      ext j
      rw [Fin.eq_zero j]
    simpa [heq] using hv (fun _ ↦ ⟨t, ht⟩)
  · rintro ⟨a, Δ, hΔ, ht⟩
    refine ⟨fun _ ↦ a, Δ, hΔ, fun v ↦ ?_⟩
    have heq : (fun j : Fin 1 ↦ a + Δ * (v j).val) = fun _ : Fin 1 ↦ a + Δ * (v 0).val := by
      ext j
      rw [Fin.eq_zero j]
    simpa [heq] using ht (v 0).val (v 0).isLt

/-- Benchmark positive witness: for every dimension $m$ and side length $k$, the full box
$[1, k]^m$ contains a side-$k$ homothetic cube. -/
theorem hasHomotheticCube_full_box (m k : ℕ) :
    (Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 k)).HasHomotheticCube m k := by
  refine ⟨fun _ ↦ 1, 1, le_rfl, fun v ↦ Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
  have hvj : (v j).val < k := (v j).isLt
  exact Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- Benchmark negative witness: the $3$-element L-shape
$\{(0,0), (1,0), (0,1)\} \subseteq \mathbb{N}^2$ contains no $2 \times 2$ homothetic cube. -/
theorem not_hasHomotheticCube_lShape :
    ¬ ({(fun _ : Fin 2 ↦ (0 : ℕ)),
        (fun j : Fin 2 ↦ if j = 0 then 1 else 0),
        (fun j : Fin 2 ↦ if j = 1 then 1 else 0)} :
          Finset (Fin 2 → ℕ)).HasHomotheticCube 2 2 := by
  rintro ⟨a, Δ, hΔ, hv⟩
  have h11 := hv (fun _ ↦ ⟨1, by decide⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h11
  rcases h11 with h | h | h
  · have h0 := congrFun h 0
    omega
  · have h1 := congrFun h 1
    simp at h1
    omega
  · have h0 := congrFun h 0
    simp at h0
    omega

/-- Benchmark negative witness: $\emptyset \subseteq \mathbb{N}^1$ contains no side-$1$
homothetic cube. -/
theorem not_hasHomotheticCube_empty_one :
    ¬ (∅ : Finset (Fin 1 → ℕ)).HasHomotheticCube 1 1 :=
  hasHomotheticCube_empty le_rfl

end HasHomotheticCube

/-! ### Furstenberg–Katznelson Cube Theorem via Hypergraph Simplex Removal -/

section FurstenbergKatznelson

private lemma m_add_one_le_pow {m k : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) : m + 1 ≤ k ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simpa using hk
    · have ih' := ih hm_pos
      calc
        m + 1 + 1 ≤ 2 * (m + 1) := by omega
        _ ≤ k * k ^ m := Nat.mul_le_mul hk ih'
        _ = k ^ (m + 1) := by ring

private noncomputable def cubeVertexEquiv (m k : ℕ) : Fin (k ^ m) ≃ (Fin m → Fin k) :=
  ((Fintype.equivFin (Fin m → Fin k)).trans (finCongr (by simp))).symm

private abbrev Edge (K : ℕ) := {e : Finset (Fin K) // e.card = K - 1}

private def missingVertex {K : ℕ} (hK : 1 ≤ K) (e : Edge K) : Fin K :=
  (Finset.univ \ e.val).min' (by
    rw [← Finset.card_pos]
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ e.val)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have he := e.property
    omega)

private lemma missingVertex_notMem {K : ℕ} (hK : 1 ≤ K) (e : Edge K) :
    missingVertex hK e ∉ e.val := by
  have hmem := Finset.min'_mem (Finset.univ \ e.val) (by
    rw [← Finset.card_pos]
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ e.val)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have he := e.property
    omega)
  exact (Finset.mem_sdiff.mp hmem).2

private lemma sdiff_eq_singleton_missingVertex {K : ℕ} (hK : 1 ≤ K) (e : Edge K) :
    Finset.univ \ e.val = {missingVertex hK e} := by
  have hcard1 : (Finset.univ \ e.val).card = 1 := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ e.val)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have he := e.property
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard1
  have hmem : missingVertex hK e ∈ Finset.univ \ e.val :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, missingVertex_notMem hK e⟩
  rw [hu] at hmem
  rw [hu, Finset.mem_singleton.mp hmem]

private lemma erase_missingVertex {K : ℕ} (hK : 1 ≤ K) (e : Edge K) :
    Finset.univ.erase (missingVertex hK e) = e.val := by
  ext u
  constructor
  · intro hu
    have hne : u ≠ missingVertex hK e := (Finset.mem_erase.mp hu).1
    by_contra hnot
    have hmem : u ∈ Finset.univ \ e.val := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩
    rw [sdiff_eq_singleton_missingVertex hK e, Finset.mem_singleton] at hmem
    exact hne hmem
  · intro hu
    refine Finset.mem_erase.mpr ⟨fun hEq ↦ ?_, Finset.mem_univ u⟩
    rw [hEq] at hu
    exact missingVertex_notMem hK e hu

private def edgeOf {K : ℕ} (t : Fin K) : Edge K :=
  ⟨Finset.univ.erase t, by simp⟩

private lemma missingVertex_edgeOf {K : ℕ} (hK : 1 ≤ K) (t : Fin K) :
    missingVertex hK (edgeOf t) = t := by
  have hmem : t ∈ Finset.univ \ (edgeOf t).val := by simp [edgeOf]
  rw [sdiff_eq_singleton_missingVertex hK (edgeOf t), Finset.mem_singleton] at hmem
  exact hmem.symm

private lemma edgeOf_missingVertex {K : ℕ} (hK : 1 ≤ K) (e : Edge K) :
    edgeOf (missingVertex hK e) = e :=
  Subtype.ext (erase_missingVertex hK e)

private def edgeEquivFin {K : ℕ} (hK : 1 ≤ K) : Edge K ≃ Fin K where
  toFun := missingVertex hK
  invFun := edgeOf
  left_inv := edgeOf_missingVertex hK
  right_inv := missingVertex_edgeOf hK

private def edgeLinearForm {m k K M : ℕ} (v : Fin K ≃ (Fin m → Fin k)) (M₀ : ℕ)
    (t : Fin K) (x : Fin K → Fin M) (j : Fin m) : ℤ :=
  ∑ u ∈ Finset.univ.erase t,
    (((x u).val : ℤ) - (M₀ : ℤ)) * (((v t j).val : ℤ) - ((v u j).val : ℤ))

private def shiftBase {m k K M : ℕ} (v : Fin K ≃ (Fin m → Fin k)) (M₀ : ℕ)
    (x : Fin K → Fin M) (j : Fin m) : ℤ :=
  - ∑ u : Fin K, (((x u).val : ℤ) - (M₀ : ℤ)) * ((v u j).val : ℤ)

private def shiftStep {K M : ℕ} (M₀ : ℕ) (x : Fin K → Fin M) : ℤ :=
  ∑ u : Fin K, (((x u).val : ℤ) - (M₀ : ℤ))

private lemma edgeLinearForm_eq_affine {m k K M : ℕ} (v : Fin K ≃ (Fin m → Fin k)) (M₀ : ℕ)
    (t : Fin K) (x : Fin K → Fin M) (j : Fin m) :
    edgeLinearForm v M₀ t x j = shiftBase v M₀ x j + shiftStep M₀ x * ((v t j).val : ℤ) := by
  have hsplit : ∑ u : Fin K,
      (((x u).val : ℤ) - (M₀ : ℤ)) * (((v t j).val : ℤ) - ((v u j).val : ℤ)) =
      edgeLinearForm v M₀ t x j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t)]
    simp [edgeLinearForm]
  rw [← hsplit, shiftBase, shiftStep, Finset.sum_mul, ← Finset.sum_neg_distrib,
    add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

private lemma edgeLinearForm_congr {m k K M : ℕ} (hK : 1 ≤ K)
    (v : Fin K ≃ (Fin m → Fin k)) (M₀ : ℕ) (e : Edge K) {x y : Fin K → Fin M}
    (hxy : ∀ u ∈ e.val, x u = y u) :
    edgeLinearForm v M₀ (missingVertex hK e) x = edgeLinearForm v M₀ (missingVertex hK e) y := by
  ext j
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [erase_missingVertex hK e] at hu
  rw [hxy u hu]

private lemma cube_inter_subset_zeroSum {m k K M : ℕ} (hk : 2 ≤ k) (hK : 1 ≤ K)
    (v : Fin K ≃ (Fin m → Fin k)) (M₀ : ℕ) (S : Finset (Fin m → ℕ))
    (hno : ¬ S.HasHomotheticCube m k)
    {x : Fin K → Fin M}
    (hx : ∀ e : Edge K, ∃ b ∈ S, ∀ j : Fin m,
      edgeLinearForm v M₀ (missingVertex hK e) x j = (b j : ℤ)) :
    shiftStep M₀ x = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- Case `shiftStep M₀ x < 0`: reflect cube from `t_max` with step `(-shiftStep M₀ x).toNat`.
    let tmax : Fin K := v.symm (fun _ ↦ ⟨k - 1, by omega⟩)
    obtain ⟨bmax, hbmaxS, hbmax⟩ := hx (edgeOf tmax)
    have hbm_eq : ∀ j : Fin m,
        shiftBase v M₀ x j + shiftStep M₀ x * ((k - 1 : ℕ) : ℤ) = (bmax j : ℤ) := by
      intro j
      have h1 := hbmax j
      rw [missingVertex_edgeOf hK tmax, edgeLinearForm_eq_affine] at h1
      have hvt : ((v tmax j).val : ℤ) = ((k - 1 : ℕ) : ℤ) := by
        simp [tmax]
      rwa [hvt] at h1
    let d : ℕ := (- shiftStep M₀ x).toNat
    have hd_pos : 1 ≤ d := by omega
    have hd_cast : (d : ℤ) = - shiftStep M₀ x := by
      dsimp only [d]
      omega
    apply hno
    refine ⟨bmax, d, hd_pos, fun w ↦ ?_⟩
    let w' : Fin m → Fin k := fun j ↦ ⟨k - 1 - (w j).val, by omega⟩
    let t : Fin K := v.symm w'
    obtain ⟨bw, hbwS, hbw⟩ := hx (edgeOf t)
    have hbw_eq : (fun j ↦ bmax j + d * (w j).val) = bw := by
      ext j
      have h1 := hbw j
      rw [missingVertex_edgeOf hK t, edgeLinearForm_eq_affine] at h1
      have hvt : ((v t j).val : ℤ) = ((k - 1 : ℕ) : ℤ) - ((w j).val : ℤ) := by
        have hwj : (w j).val ≤ k - 1 := by have := (w j).isLt; omega
        simp [t, w', Int.ofNat_sub hwj]
      rw [hvt] at h1
      have hcast : ((bmax j + d * (w j).val : ℕ) : ℤ) = (bw j : ℤ) := by
        push_cast
        rw [hd_cast, ← hbm_eq j, ← h1]
        ring
      exact Int.ofNat.inj hcast
    rwa [hbw_eq]
  · -- Case `0 < shiftStep M₀ x`: take base at `t₀ = v.symm 0` and step `(shiftStep M₀ x).toNat`.
    let t₀ : Fin K := v.symm (fun _ ↦ ⟨0, by omega⟩)
    obtain ⟨b₀, hb₀S, hb₀⟩ := hx (edgeOf t₀)
    have hb₀_eq : ∀ j : Fin m, shiftBase v M₀ x j = (b₀ j : ℤ) := by
      intro j
      have h1 := hb₀ j
      rw [missingVertex_edgeOf hK t₀, edgeLinearForm_eq_affine] at h1
      have hvt : ((v t₀ j).val : ℤ) = 0 := by simp [t₀]
      simpa [hvt] using h1
    let d : ℕ := (shiftStep M₀ x).toNat
    have hd_pos : 1 ≤ d := by omega
    have hd_cast : (d : ℤ) = shiftStep M₀ x := by
      dsimp only [d]
      omega
    apply hno
    refine ⟨b₀, d, hd_pos, fun w ↦ ?_⟩
    let t : Fin K := v.symm w
    obtain ⟨bw, hbwS, hbw⟩ := hx (edgeOf t)
    have hbw_eq : (fun j ↦ b₀ j + d * (w j).val) = bw := by
      ext j
      have h1 := hbw j
      rw [missingVertex_edgeOf hK t, edgeLinearForm_eq_affine] at h1
      have hvt : ((v t j).val : ℤ) = ((w j).val : ℤ) := by simp [t]
      rw [hvt] at h1
      have hcast : ((b₀ j + d * (w j).val : ℕ) : ℤ) = (bw j : ℤ) := by
        push_cast
        rw [hd_cast, ← hb₀_eq j, ← h1]
      exact Int.ofNat.inj hcast
    rwa [hbw_eq]

private lemma card_zeroSum_le {K M : ℕ} (hK : 1 ≤ K) (M₀ : ℕ) :
    {x : Fin K → Fin M | shiftStep M₀ x = 0}.ncard ≤ M ^ (K - 1) := by
  let t₀ : Fin K := ⟨0, hK⟩
  let Z : Set (Fin K → Fin M) := {x | shiftStep M₀ x = 0}
  let f : (Fin K → Fin M) → (↥(Finset.univ.erase t₀) → Fin M) := fun x u ↦ x u.val
  have hinj : Set.InjOn f Z := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hstep : shiftStep M₀ x₁ = shiftStep M₀ x₂ := by rw [hx₁, hx₂]
    rw [shiftStep, shiftStep, ← Finset.add_sum_erase _ _ (Finset.mem_univ t₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)] at hstep
    have hsum_eq : ∑ u ∈ Finset.univ.erase t₀, (((x₁ u).val : ℤ) - (M₀ : ℤ)) =
        ∑ u ∈ Finset.univ.erase t₀, (((x₂ u).val : ℤ) - (M₀ : ℤ)) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hxu : x₁ u = x₂ u := congrFun hEq ⟨u, hu⟩
      rw [hxu]
    rw [hsum_eq] at hstep
    have ht₀ : x₁ t₀ = x₂ t₀ := Fin.ext (by omega)
    funext u
    by_cases hu : u = t₀
    · subst hu; exact ht₀
    · exact congrFun hEq ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩⟩
  calc
    Z.ncard = (f '' Z).ncard := (Set.InjOn.ncard_image hinj).symm
    _ ≤ (Set.univ : Set (↥(Finset.univ.erase t₀) → Fin M)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card (↥(Finset.univ.erase t₀) → Fin M) := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ = M ^ (K - 1) := by simp

private lemma lower_bound_cube_inter {m k N : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (hN : 1 ≤ N)
    (v : Fin (k ^ m) ≃ (Fin m → Fin k)) {S : Finset (Fin m → ℕ)}
    (hS : S ⊆ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 N)) :
    let K := k ^ m
    let C₀ := (m + 1) * K * k + K
    let M₀ := C₀ * N
    let M := 2 * C₀ * N + 1
    have hK : 1 ≤ K := Nat.one_le_pow m k (by omega)
    let E : Edge K → Set (Fin K → Fin M) := fun e ↦
      {x | ∃ b ∈ S, ∀ j : Fin m, edgeLinearForm v M₀ (missingVertex hK e) x j = (b j : ℤ)}
    let Z : Set (Fin K → Fin M) := {x | shiftStep M₀ x = 0}
    #S * N ^ (K - (m + 1)) ≤ ((⋂ e, E e) ∩ Z).ncard := by
  classical
  intro K C₀ M₀ M hK E Z
  have hm1_le_K : m + 1 ≤ K := m_add_one_le_pow hm hk
  let t₀ : Fin K := v.symm (fun _ ↦ ⟨0, by omega⟩)
  let t_e : Fin m → Fin K := fun j ↦
    v.symm (fun i ↦ if i = j then ⟨1, by omega⟩ else ⟨0, by omega⟩)
  have ht_e_inj : Function.Injective t_e := by
    intro j₁ j₂ hEq
    have hfun := congrArg (fun t ↦ (v t j₁).val) hEq
    simp only [t_e, Equiv.apply_symm_apply, ↓reduceIte] at hfun
    by_contra hne
    simp [hne] at hfun
  have ht₀_notMem : t₀ ∉ Finset.univ.image t_e := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j hEq
    have hfun := congrArg (fun t ↦ (v t j).val) hEq
    simp [t_e, t₀] at hfun
  let B₀ : Finset (Fin K) := insert t₀ (Finset.univ.image t_e)
  have hB₀_card : B₀.card = m + 1 := by
    rw [Finset.card_insert_of_notMem ht₀_notMem,
      Finset.card_image_of_injective _ ht_e_inj, Finset.card_univ, Fintype.card_fin]
  let R : Finset (Fin K) := Finset.univ \ B₀
  have hR_card : R.card = K - (m + 1) := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B₀)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    change R.card + B₀.card = K at hsum
    rw [hB₀_card] at hsum
    omega
  have hR_not_t₀ : t₀ ∉ R := fun h ↦
    (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self t₀ _)
  have hR_not_te : ∀ j : Fin m, t_e j ∉ R := fun j h ↦
    (Finset.mem_sdiff.mp h).2
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  let Dom := ↥S × (↥R → ↥(Finset.Icc 1 N))
  let buildY : Dom → Fin K → ℤ := fun ⟨⟨b, _⟩, g⟩ u ↦
    let y_out : Fin K → ℤ := fun w ↦ if hw : w ∈ R then ((g ⟨w, hw⟩).val : ℤ) else 0
    let y_edge : Fin m → ℤ := fun j ↦
      - (b j : ℤ) - ∑ w ∈ R, y_out w * ((v w j).val : ℤ)
    if u ∈ R then y_out u
    else if u = t₀ then - (∑ j : Fin m, y_edge j) - ∑ w ∈ R, y_out w
    else ∑ j : Fin m, if u = t_e j then y_edge j else 0
  have hbuildY_bound : ∀ d : Dom, ∀ u : Fin K, |buildY d u| ≤ (M₀ : ℤ) := by
    rintro ⟨⟨b, hb⟩, g⟩ u
    let y_out : Fin K → ℤ := fun w ↦ if hw : w ∈ R then ((g ⟨w, hw⟩).val : ℤ) else 0
    let y_edge : Fin m → ℤ := fun j ↦
      - (b j : ℤ) - ∑ w ∈ R, y_out w * ((v w j).val : ℤ)
    have hb_le : ∀ j : Fin m, b j ≤ N := fun j ↦
      (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (hS hb) j)).2
    have hy_out_le : ∀ w : Fin K, |y_out w| ≤ (N : ℤ) := by
      intro w
      dsimp only [y_out]
      split_ifs with hw
      · have hw_icc := Finset.mem_Icc.mp (g ⟨w, hw⟩).property
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hw_icc.2
      · simp
    have hy_out_sum : ∑ w ∈ R, |y_out w| ≤ (K : ℤ) * (N : ℤ) := by
      calc
        ∑ w ∈ R, |y_out w| ≤ ∑ _w ∈ R, (N : ℤ) := Finset.sum_le_sum fun w _ ↦ hy_out_le w
        _ = (R.card : ℤ) * (N : ℤ) := by simp [Finset.sum_const]
        _ ≤ (K : ℤ) * (N : ℤ) := by
          gcongr
          exact_mod_cast (by omega : R.card ≤ K)
    have hy_edge_le : ∀ j : Fin m, |y_edge j| ≤ ((K * k + 1 : ℕ) : ℤ) * (N : ℤ) := by
      intro j
      have hterm : ∀ w ∈ R, |y_out w * ((v w j).val : ℤ)| ≤ (N : ℤ) * (k : ℤ) := by
        intro w _
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((v w j).val : ℤ))]
        have hvk : ((v w j).val : ℤ) ≤ (k : ℤ) := by exact_mod_cast (v w j).isLt.le
        exact mul_le_mul (hy_out_le w) hvk (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hsum_le : |∑ w ∈ R, y_out w * ((v w j).val : ℤ)| ≤ (K : ℤ) * ((N : ℤ) * (k : ℤ)) := by
        calc
          |∑ w ∈ R, y_out w * ((v w j).val : ℤ)|
              ≤ ∑ w ∈ R, |y_out w * ((v w j).val : ℤ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _w ∈ R, (N : ℤ) * (k : ℤ) := Finset.sum_le_sum hterm
          _ = (R.card : ℤ) * ((N : ℤ) * (k : ℤ)) := by simp [Finset.sum_const]
          _ ≤ (K : ℤ) * ((N : ℤ) * (k : ℤ)) := by
            gcongr
            exact_mod_cast (by omega : R.card ≤ K)
      calc
        |y_edge j| = |-(b j : ℤ) - ∑ w ∈ R, y_out w * ((v w j).val : ℤ)| := rfl
        _ ≤ |-(b j : ℤ)| + |∑ w ∈ R, y_out w * ((v w j).val : ℤ)| := abs_sub _ _
        _ ≤ (N : ℤ) + (K : ℤ) * ((N : ℤ) * (k : ℤ)) := by
          rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
          exact add_le_add (by exact_mod_cast hb_le j) hsum_le
        _ = ((K * k + 1 : ℕ) : ℤ) * (N : ℤ) := by push_cast; ring
    have hC₀_ge1 : (1 : ℤ) ≤ (C₀ : ℤ) := by
      have h1 : 1 ≤ C₀ := by
        dsimp only [C₀]
        omega
      exact_mod_cast h1
    have hK_mul_k : K * k + 1 ≤ C₀ := by
      dsimp only [C₀]
      have hmul : K * k ≤ (m + 1) * (K * k) := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
      have hmul' : K * k ≤ (m + 1) * K * k := by simpa [mul_assoc] using hmul
      omega
    dsimp only [buildY]
    change |if u ∈ R then y_out u
      else if u = t₀ then - (∑ j : Fin m, y_edge j) - ∑ w ∈ R, y_out w
      else ∑ j : Fin m, if u = t_e j then y_edge j else 0| ≤ (M₀ : ℤ)
    split_ifs with huR hut₀
    · calc
        |y_out u| ≤ (N : ℤ) := hy_out_le u
        _ ≤ (C₀ : ℤ) * (N : ℤ) := le_mul_of_one_le_left (Nat.cast_nonneg _) hC₀_ge1
        _ = (M₀ : ℤ) := by push_cast [M₀]; rfl
    · have hsum_edge : |∑ j : Fin m, y_edge j| ≤
          (m : ℤ) * (((K * k + 1 : ℕ) : ℤ) * (N : ℤ)) := by
        calc
          |∑ j : Fin m, y_edge j| ≤ ∑ j : Fin m, |y_edge j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin m, ((K * k + 1 : ℕ) : ℤ) * (N : ℤ) :=
              Finset.sum_le_sum fun j _ ↦ hy_edge_le j
          _ = (m : ℤ) * (((K * k + 1 : ℕ) : ℤ) * (N : ℤ)) := by simp [Finset.sum_const]
      have hm_le_Kk : m ≤ K * k := by
        calc
          m ≤ m + 1 := Nat.le_succ m
          _ ≤ K := hm1_le_K
          _ ≤ K * k := Nat.le_mul_of_pos_right K (by omega)
      have hcomb : m * (K * k + 1) + K ≤ C₀ := by
        dsimp only [C₀]
        nlinarith
      calc
        |-(∑ j : Fin m, y_edge j) - ∑ w ∈ R, y_out w|
            ≤ |-(∑ j : Fin m, y_edge j)| + |∑ w ∈ R, y_out w| := abs_sub _ _
        _ ≤ (m : ℤ) * (((K * k + 1 : ℕ) : ℤ) * (N : ℤ)) + (K : ℤ) * (N : ℤ) := by
          rw [abs_neg]
          exact add_le_add hsum_edge ((Finset.abs_sum_le_sum_abs _ _).trans hy_out_sum)
        _ = ((m * (K * k + 1) + K : ℕ) : ℤ) * (N : ℤ) := by push_cast; ring
        _ ≤ (C₀ : ℤ) * (N : ℤ) := by gcongr
        _ = (M₀ : ℤ) := by push_cast [M₀]; rfl
    · have hj_le : |∑ j : Fin m, if u = t_e j then y_edge j else 0| ≤
          ((K * k + 1 : ℕ) : ℤ) * (N : ℤ) := by
        by_cases hex : ∃ j₀ : Fin m, u = t_e j₀
        · obtain ⟨j₀, rfl⟩ := hex
          have hcollapse : (∑ j : Fin m, if t_e j₀ = t_e j then y_edge j else 0) = y_edge j₀ := by
            rw [Finset.sum_eq_single j₀]
            · simp
            · intro j _ hjne
              have hne' : t_e j₀ ≠ t_e j := fun h ↦ hjne (ht_e_inj h).symm
              simp [hne']
            · intro h; exact absurd (Finset.mem_univ j₀) h
          rw [hcollapse]
          exact hy_edge_le j₀
        · push Not at hex
          have h0 : (∑ j : Fin m, if u = t_e j then y_edge j else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            split_ifs with h
            · exact absurd h (hex j)
            · rfl
          rw [h0, abs_zero]
          positivity
      calc
        |∑ j : Fin m, if u = t_e j then y_edge j else 0|
            ≤ ((K * k + 1 : ℕ) : ℤ) * (N : ℤ) := hj_le
        _ ≤ (C₀ : ℤ) * (N : ℤ) := by gcongr
        _ = (M₀ : ℤ) := by push_cast [M₀]; rfl
  let encode : Dom → (Fin K → Fin M) := fun d u ↦
    ⟨(buildY d u + (M₀ : ℤ)).toNat, by
      have hb := abs_le.mp (hbuildY_bound d u)
      have hM_eq : (M : ℤ) = 2 * (M₀ : ℤ) + 1 := by
        dsimp only [M, M₀]
        push_cast
        ring
      omega⟩
  have hencode_y : ∀ d u, (((encode d u).val : ℤ) - (M₀ : ℤ)) = buildY d u := by
    intro d u
    have hb := abs_le.mp (hbuildY_bound d u)
    dsimp only [encode]
    omega
  have hencode_val : ∀ d u, ((encode d u).val : ℤ) = buildY d u + (M₀ : ℤ) := by
    intro d u
    have hb := abs_le.mp (hbuildY_bound d u)
    dsimp only [encode]
    omega
  have hpart_sum : ∀ f : Fin K → ℤ,
      ∑ u : Fin K, f u = f t₀ + (∑ j : Fin m, f (t_e j)) + ∑ w ∈ R, f w := by
    intro f
    have hdisj1 : Disjoint B₀ R := disjoint_sdiff_self_right
    have hunion1 : B₀ ∪ R = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ B₀)
    have hdisj2 : Disjoint ({t₀} : Finset (Fin K)) (Finset.univ.image t_e) :=
      Finset.disjoint_singleton_left.mpr ht₀_notMem
    rw [← hunion1, Finset.sum_union hdisj1]
    dsimp only [B₀]
    rw [← Finset.singleton_union, Finset.sum_union hdisj2, Finset.sum_singleton,
      Finset.sum_image (fun j₁ _ j₂ _ h ↦ ht_e_inj h)]
  have hyR : ∀ (b : Fin m → ℕ) (hb : b ∈ S) (g : ↥R → ↥(Finset.Icc 1 N))
      (w : Fin K) (hw : w ∈ R), buildY (⟨b, hb⟩, g) w = ((g ⟨w, hw⟩).val : ℤ) := by
    intro b hb g w hw
    simp only [buildY, hw, ↓reduceIte, ↓reduceDIte]
  have hyt₀ : ∀ (b : Fin m → ℕ) (hb : b ∈ S) (g : ↥R → ↥(Finset.Icc 1 N)),
      buildY (⟨b, hb⟩, g) t₀ =
        - (∑ j : Fin m, (- (b j : ℤ) - ∑ w ∈ R,
            (if hw : w ∈ R then ((g ⟨w, hw⟩).val : ℤ) else 0) * ((v w j).val : ℤ))) -
          ∑ w ∈ R, if hw : w ∈ R then ((g ⟨w, hw⟩).val : ℤ) else 0 := by
    intro b hb g
    simp only [buildY, hR_not_t₀, ↓reduceIte]
  have hyte : ∀ (b : Fin m → ℕ) (hb : b ∈ S) (g : ↥R → ↥(Finset.Icc 1 N)) (j : Fin m),
      buildY (⟨b, hb⟩, g) (t_e j) =
        - (b j : ℤ) - ∑ w ∈ R,
          (if hw : w ∈ R then ((g ⟨w, hw⟩).val : ℤ) else 0) * ((v w j).val : ℤ) := by
    intro b hb g j
    have hne : t_e j ≠ t₀ := fun h ↦
      ht₀_notMem (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
    simp only [buildY, hR_not_te j, ↓reduceIte, hne]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne' : t_e j ≠ t_e i := fun h ↦ hij (ht_e_inj h).symm
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ j) h
  have hencode_step : ∀ d : Dom, shiftStep M₀ (encode d) = 0 := by
    rintro ⟨⟨b, hb⟩, g⟩
    have hte_eq : (∑ j : Fin m, buildY (⟨b, hb⟩, g) (t_e j)) =
        ∑ j : Fin m, (- (b j : ℤ) - ∑ w ∈ R,
          (if hw : w ∈ R then ((g ⟨w, hw⟩).val : ℤ) else 0) * ((v w j).val : ℤ)) :=
      Finset.sum_congr rfl fun j _ ↦ hyte b hb g j
    have hR_eq : (∑ w ∈ R, buildY (⟨b, hb⟩, g) w) =
        ∑ w ∈ R, if hw : w ∈ R then ((g ⟨w, hw⟩).val : ℤ) else 0 :=
      Finset.sum_congr rfl fun w hw ↦ by
        rw [hyR b hb g w hw]
        simp only [hw, ↓reduceDIte]
    rw [shiftStep]
    simp_rw [hencode_y]
    rw [hpart_sum, hyt₀ b hb g, hte_eq, hR_eq]
    ring
  have hencode_base : ∀ (b : Fin m → ℕ) (hb : b ∈ S) (g : ↥R → ↥(Finset.Icc 1 N)) (j : Fin m),
      shiftBase v M₀ (encode ⟨⟨b, hb⟩, g⟩) j = (b j : ℤ) := by
    intro b hb g j
    rw [shiftBase]
    simp_rw [hencode_y]
    rw [hpart_sum (fun u ↦ buildY (⟨b, hb⟩, g) u * ((v u j).val : ℤ)), hyt₀ b hb g]
    have ht₀0 : ((v t₀ j).val : ℤ) = 0 := by simp [t₀]
    have hte_sum : (∑ i : Fin m, buildY (⟨b, hb⟩, g) (t_e i) * ((v (t_e i) j).val : ℤ)) =
        - (b j : ℤ) - ∑ w ∈ R,
          (if hw : w ∈ R then ((g ⟨w, hw⟩).val : ℤ) else 0) * ((v w j).val : ℤ) := by
      rw [Finset.sum_eq_single j]
      · have hvv : ((v (t_e j) j).val : ℤ) = 1 := by simp [t_e]
        rw [hyte b hb g j, hvv, mul_one]
      · intro i _ hij
        have hvv : ((v (t_e i) j).val : ℤ) = 0 := by simp [t_e, hij.symm]
        rw [hvv, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hR_sum : ∑ w ∈ R, buildY (⟨b, hb⟩, g) w * ((v w j).val : ℤ) =
        ∑ w ∈ R, (if hw : w ∈ R then ((g ⟨w, hw⟩).val : ℤ) else 0) * ((v w j).val : ℤ) :=
      Finset.sum_congr rfl fun w hw ↦ by simp only [hyR b hb g w hw, hw, ↓reduceDIte]
    rw [ht₀0, mul_zero, zero_add, hte_sum, hR_sum]
    ring
  have hencode_mem : ∀ d : Dom, encode d ∈ (⋂ e, E e) ∩ Z := by
    rintro ⟨⟨b, hb⟩, g⟩
    have hZ : encode ⟨⟨b, hb⟩, g⟩ ∈ Z := hencode_step ⟨⟨b, hb⟩, g⟩
    have hE : encode ⟨⟨b, hb⟩, g⟩ ∈ ⋂ e, E e := by
      refine Set.mem_iInter.mpr fun e ↦ ⟨b, hb, fun j ↦ ?_⟩
      rw [edgeLinearForm_eq_affine, (show shiftStep M₀ (encode ⟨⟨b, hb⟩, g⟩) = 0 from hZ),
        zero_mul, add_zero, hencode_base b hb g j]
    exact ⟨hE, hZ⟩
  have hencode_inj : Function.Injective encode := by
    rintro ⟨⟨b₁, hb₁⟩, g₁⟩ ⟨⟨b₂, hb₂⟩, g₂⟩ hEq
    have hg : g₁ = g₂ := by
      funext w
      have hval : ((encode (⟨b₁, hb₁⟩, g₁) w.val).val : ℤ) =
          ((encode (⟨b₂, hb₂⟩, g₂) w.val).val : ℤ) := by
        rw [hEq]
      have hw1 := hencode_val (⟨b₁, hb₁⟩, g₁) w.val
      have hw2 := hencode_val (⟨b₂, hb₂⟩, g₂) w.val
      have hy1 := hyR b₁ hb₁ g₁ w.val w.property
      have hy2 := hyR b₂ hb₂ g₂ w.val w.property
      have hw' : ((g₁ w).val : ℤ) = ((g₂ w).val : ℤ) := by linarith
      exact Subtype.ext (Int.ofNat.inj hw')
    have hb : b₁ = b₂ := by
      funext j
      have hshift : shiftBase v M₀ (encode ⟨⟨b₁, hb₁⟩, g₁⟩) j =
          shiftBase v M₀ (encode ⟨⟨b₂, hb₂⟩, g₂⟩) j := by
        rw [hEq]
      rw [hencode_base b₁ hb₁ g₁ j, hencode_base b₂ hb₂ g₂ j] at hshift
      exact Int.ofNat.inj hshift
    cases hg
    have hbb : (⟨b₁, hb₁⟩ : ↥S) = ⟨b₂, hb₂⟩ := Subtype.ext hb
    rw [hbb]
  have hrange_sub : Set.range encode ⊆ (⋂ e, E e) ∩ Z := by
    rintro x ⟨d, rfl⟩
    exact hencode_mem d
  have hcard_dom : Fintype.card Dom = #S * N ^ (K - (m + 1)) := by
    dsimp only [Dom]
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_coe, Nat.card_Icc, hR_card, show N + 1 - 1 = N by omega]
  calc
    #S * N ^ (K - (m + 1)) = Fintype.card Dom := hcard_dom.symm
    _ = (Set.univ : Set Dom).ncard := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
    _ = (encode '' Set.univ).ncard := (Set.ncard_image_of_injective _ hencode_inj).symm
    _ = (Set.range encode).ncard := by rw [Set.image_univ]
    _ ≤ ((⋂ e, E e) ∩ Z).ncard := Set.ncard_le_ncard hrange_sub (Set.toFinite _)

private lemma upper_bound_sdiff_inter_zeroSum {K M : ℕ} (hK : 1 ≤ K) (M₀ : ℕ)
    (e : Edge K) {D : Set (Fin K → Fin M)} (hD : HypergraphRegularity.Loeb.IsDep e.val D) :
    let Z : Set (Fin K → Fin M) := {x | shiftStep M₀ x = 0}
    (D ∩ Z).ncard * M ≤ D.ncard := by
  intro Z
  let f : (Fin K → Fin M) × Fin M → (Fin K → Fin M) :=
    fun ⟨x, r⟩ ↦ Function.update x (missingVertex hK e) r
  have himg : f '' ((D ∩ Z) ×ˢ (Set.univ : Set (Fin M))) ⊆ D := by
    rintro _ ⟨⟨x, r⟩, ⟨⟨hxD, _⟩, _⟩, rfl⟩
    refine (hD (Function.update x (missingVertex hK e) r) x fun u hu ↦ ?_).mpr hxD
    have hne : u ≠ missingVertex hK e := fun hEq ↦
      missingVertex_notMem hK e (hEq ▸ hu)
    exact Function.update_of_ne hne r x
  have hinj : Set.InjOn f ((D ∩ Z) ×ˢ (Set.univ : Set (Fin M))) := by
    rintro ⟨x₁, r₁⟩ ⟨⟨_, hx₁Z⟩, _⟩ ⟨x₂, r₂⟩ ⟨⟨_, hx₂Z⟩, _⟩ hEq
    have hr : r₁ = r₂ := by
      have hmiss := congrFun hEq (missingVertex hK e)
      simpa [f] using hmiss
    have hx_ne : ∀ u ≠ missingVertex hK e, x₁ u = x₂ u := by
      intro u hu
      have h1 := congrFun hEq u
      simpa [f, hu] using h1
    have hstep : shiftStep M₀ x₁ = shiftStep M₀ x₂ := by rw [hx₁Z, hx₂Z]
    rw [shiftStep, shiftStep,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (missingVertex hK e)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (missingVertex hK e))] at hstep
    have hsum_eq : ∑ u ∈ Finset.univ.erase (missingVertex hK e), (((x₁ u).val : ℤ) - (M₀ : ℤ)) =
        ∑ u ∈ Finset.univ.erase (missingVertex hK e), (((x₂ u).val : ℤ) - (M₀ : ℤ)) := by
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [hx_ne u (Finset.mem_erase.mp hu).1]
    rw [hsum_eq] at hstep
    have hmiss_x : x₁ (missingVertex hK e) = x₂ (missingVertex hK e) := Fin.ext (by omega)
    have hx : x₁ = x₂ := by
      funext u
      by_cases hu : u = missingVertex hK e
      · subst hu; exact hmiss_x
      · exact hx_ne u hu
    exact Prod.ext hx hr
  calc
    (D ∩ Z).ncard * M
        = (D ∩ Z).ncard * (Set.univ : Set (Fin M)).ncard := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    _ = ((D ∩ Z) ×ˢ (Set.univ : Set (Fin M))).ncard := (Set.ncard_prod).symm
    _ = (f '' ((D ∩ Z) ×ˢ (Set.univ : Set (Fin M)))).ncard :=
        (Set.InjOn.ncard_image hinj).symm
    _ ≤ D.ncard := Set.ncard_le_ncard himg (Set.toFinite D)

/-- **Furstenberg–Katznelson Cube Theorem**: for every dimension $m \ge 1$, side length
$k \ge 1$, and density $\alpha > 0$, there exists $N_0 \ge 1$ such that for all $N \ge N_0$,
every subset $S \subseteq \{1, \dots, N\}^m$ of cardinality $|S| \ge \alpha N^m$ contains a
homothetic cube of side length $k$, proved under standard Lean axioms from
`simplex_removal_fin`. -/
theorem furstenberg_katznelson_cube {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        ∀ S : Finset (Fin m → ℕ),
          S ⊆ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 N) →
          α * (N : ℝ) ^ m ≤ (#S : ℝ) →
          S.HasHomotheticCube m k := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨1, le_rfl, fun N hN S _ hdens ↦ ?_⟩
    have hpos : (0 : ℝ) < (#S : ℝ) := lt_of_lt_of_le (by positivity) hdens
    have hcard : 0 < S.card := Nat.cast_pos.mp hpos
    exact HasHomotheticCube.of_one (Finset.card_pos.mp hcard)
  have hk2 : 2 ≤ k := by omega
  let K : ℕ := k ^ m
  have hm1_le_K : m + 1 ≤ K := m_add_one_le_pow hm hk2
  have hK1 : 1 ≤ K := by omega
  have hK2 : 2 ≤ K := by omega
  let C₀ : ℕ := (m + 1) * K * k + K
  let C₁ : ℕ := 2 * C₀ + 1
  have hC₁_pos : 0 < C₁ := by positivity
  let ε : ℝ := α / (2 * (K : ℝ) * (C₁ : ℝ) ^ (K - 1))
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hrem⟩ :=
    HypergraphRegularity.Loeb.simplex_removal_fin (k := K) (r := K - 1) (by omega) (by omega) hε
  refine ⟨max 1 ⌈1 / δ⌉₊, le_max_left _ _, fun N hN S hS hdens ↦ ?_⟩
  by_contra hnoCube
  have hN1 : 1 ≤ N := (le_max_left 1 _).trans hN
  have hN_ceil : ⌈1 / δ⌉₊ ≤ N := (le_max_right 1 _).trans hN
  let M₀ : ℕ := C₀ * N
  let M : ℕ := 2 * C₀ * N + 1
  have hM_pos : 0 < M := by positivity
  have hN_le_M : N ≤ M := by
    have hC₀_pos : 1 ≤ C₀ := by
      dsimp only [C₀]
      omega
    dsimp only [M]
    nlinarith
  have hM_le_C₁N : M ≤ C₁ * N := by
    dsimp only [M, C₁]
    nlinarith
  let v : Fin K ≃ (Fin m → Fin k) := cubeVertexEquiv m k
  let E : Edge K → Set (Fin K → Fin M) := fun e ↦
    {x | ∃ b ∈ S, ∀ j : Fin m, edgeLinearForm v M₀ (missingVertex hK1 e) x j = (b j : ℤ)}
  let Z : Set (Fin K → Fin M) := {x | shiftStep M₀ x = 0}
  have hE_dep : ∀ e : Edge K, HypergraphRegularity.Loeb.IsDep e.val (E e) := by
    intro e x y hxy
    simp only [E, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨b, hbS, hb⟩ <;> refine ⟨b, hbS, fun j ↦ ?_⟩
    · rw [← edgeLinearForm_congr hK1 v M₀ e hxy]; exact hb j
    · rw [edgeLinearForm_congr hK1 v M₀ e hxy]; exact hb j
  have hInter_sub_Z : (⋂ e, E e) ⊆ Z := fun x hx ↦
    cube_inter_subset_zeroSum hk2 hK1 v M₀ S hnoCube (Set.mem_iInter.mp hx)
  have hprob_le : HypergraphRegularity.Loeb.finProb (⋂ e, E e) ≤ δ := by
    rw [HypergraphRegularity.Loeb.finProb_def]
    have hncard_le : (⋂ e, E e).ncard ≤ M ^ (K - 1) :=
      (Set.ncard_le_ncard hInter_sub_Z (Set.toFinite Z)).trans (card_zeroSum_le hK1 M₀)
    have hM_pow : (M : ℝ) ^ K = (M : ℝ) ^ (K - 1) * (M : ℝ) := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega]
      rw [pow_succ]
    have hdiv_le : ((⋂ e, E e).ncard : ℝ) / ((M : ℝ) ^ K) ≤ 1 / (M : ℝ) := by
      rw [hM_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have hcast : ((⋂ e, E e).ncard : ℝ) ≤ (M : ℝ) ^ (K - 1) := by exact_mod_cast hncard_le
      nlinarith
    have h1M_le_δ : 1 / (M : ℝ) ≤ δ := by
      have h1 : 1 / δ ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hN_ceil)
      have h2 : 1 ≤ δ * (N : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp h1
      have h3 : 1 ≤ δ * (M : ℝ) :=
        h2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hN_le_M) hδ.le)
      exact (div_le_iff₀ (by positivity)).mpr h3
    exact hdiv_le.trans h1M_le_δ
  obtain ⟨E', hE'_dep, hE'_sub, hE'_diff, hE'_empty⟩ := hrem hM_pos E hE_dep hprob_le
  have hlow : α * (N : ℝ) ^ (K - 1) ≤ (((⋂ e, E e) ∩ Z).ncard : ℝ) := by
    have hnat := lower_bound_cube_inter hm hk2 hN1 v hS
    have hreal : (#S : ℝ) * (N : ℝ) ^ (K - (m + 1)) ≤ (((⋂ e, E e) ∩ Z).ncard : ℝ) := by
      exact_mod_cast hnat
    have hexp : (N : ℝ) ^ (K - 1) = (N : ℝ) ^ m * (N : ℝ) ^ (K - (m + 1)) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      α * (N : ℝ) ^ (K - 1) = (α * (N : ℝ) ^ m) * (N : ℝ) ^ (K - (m + 1)) := by
        rw [hexp, mul_assoc]
      _ ≤ (#S : ℝ) * (N : ℝ) ^ (K - (m + 1)) :=
        mul_le_mul_of_nonneg_right hdens (by positivity)
      _ ≤ (((⋂ e, E e) ∩ Z).ncard : ℝ) := hreal
  have hcov : (⋂ e, E e) ∩ Z ⊆ ⋃ e : Edge K, ((E e \ E' e) ∩ Z) := by
    intro x ⟨hxE, hxZ⟩
    have hnot : x ∉ ⋂ e, E' e := by rw [hE'_empty]; exact Set.notMem_empty x
    simp only [Set.mem_iInter, not_forall] at hnot
    obtain ⟨e, he⟩ := hnot
    exact Set.mem_iUnion.mpr ⟨e, ⟨Set.mem_iInter.mp hxE e, he⟩, hxZ⟩
  have hdiff_le : ∀ e : Edge K,
      (((E e \ E' e) ∩ Z).ncard : ℝ) ≤ (α / (2 * (K : ℝ))) * (N : ℝ) ^ (K - 1) := by
    intro e
    have hD_dep : HypergraphRegularity.Loeb.IsDep e.val (E e \ E' e) :=
      (hE_dep e).sdiff (hE'_dep e)
    have hmul := upper_bound_sdiff_inter_zeroSum hK1 M₀ e hD_dep
    have hprobD := hE'_diff e
    rw [HypergraphRegularity.Loeb.finProb_def] at hprobD
    have hD_le : ((E e \ E' e).ncard : ℝ) ≤ ε * (M : ℝ) ^ K :=
      (div_le_iff₀ (by positivity)).mp hprobD
    have hM_pow : (M : ℝ) ^ K = (M : ℝ) ^ (K - 1) * (M : ℝ) := by
      conv_lhs => rw [show K = (K - 1) + 1 by omega]
      rw [pow_succ]
    have hDZ_mul : (((E e \ E' e) ∩ Z).ncard : ℝ) * (M : ℝ) ≤
        (ε * (M : ℝ) ^ (K - 1)) * (M : ℝ) := by
      calc
        (((E e \ E' e) ∩ Z).ncard : ℝ) * (M : ℝ) ≤ ((E e \ E' e).ncard : ℝ) := by
          exact_mod_cast hmul
        _ ≤ ε * (M : ℝ) ^ K := hD_le
        _ = (ε * (M : ℝ) ^ (K - 1)) * (M : ℝ) := by rw [hM_pow]; ring
    have hDZ_le : (((E e \ E' e) ∩ Z).ncard : ℝ) ≤ ε * (M : ℝ) ^ (K - 1) :=
      le_of_mul_le_mul_right hDZ_mul (by positivity)
    have hM_pow_le : (M : ℝ) ^ (K - 1) ≤ (C₁ : ℝ) ^ (K - 1) * (N : ℝ) ^ (K - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hM_le_C₁N) _
    calc
      (((E e \ E' e) ∩ Z).ncard : ℝ) ≤ ε * (M : ℝ) ^ (K - 1) := hDZ_le
      _ ≤ ε * ((C₁ : ℝ) ^ (K - 1) * (N : ℝ) ^ (K - 1)) :=
          mul_le_mul_of_nonneg_left hM_pow_le hε.le
      _ = (α / (2 * (K : ℝ))) * (N : ℝ) ^ (K - 1) := by
          dsimp only [ε]
          have hK_ne : (K : ℝ) ≠ 0 := by positivity
          have hC₁_ne : (C₁ : ℝ) ^ (K - 1) ≠ 0 := by positivity
          field_simp [hK_ne, hC₁_ne]
  have hbiUnion_le : ∀ (I : Finset (Edge K)) (F : Edge K → Set (Fin K → Fin M)),
      (⋃ e ∈ I, F e).ncard ≤ ∑ e ∈ I, (F e).ncard := by
    intro I F
    induction I using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  have hup_nat : ((⋂ e, E e) ∩ Z).ncard ≤ ∑ e : Edge K, ((E e \ E' e) ∩ Z).ncard := by
    have hunion_eq : (⋃ e : Edge K, ((E e \ E' e) ∩ Z)) =
        ⋃ e ∈ (Finset.univ : Finset (Edge K)), ((E e \ E' e) ∩ Z) := by
      ext x; simp
    calc
      ((⋂ e, E e) ∩ Z).ncard ≤ (⋃ e : Edge K, ((E e \ E' e) ∩ Z)).ncard :=
        Set.ncard_le_ncard hcov (Set.finite_iUnion fun _ ↦ Set.toFinite _)
      _ = (⋃ e ∈ (Finset.univ : Finset (Edge K)), ((E e \ E' e) ∩ Z)).ncard := by
        rw [hunion_eq]
      _ ≤ ∑ e : Edge K, ((E e \ E' e) ∩ Z).ncard :=
        hbiUnion_le Finset.univ (fun e ↦ ((E e \ E' e) ∩ Z))
  have hcard_edge : (Fintype.card (Edge K) : ℝ) = (K : ℝ) := by
    rw [Fintype.card_congr (edgeEquivFin hK1), Fintype.card_fin]
  have hup : (((⋂ e, E e) ∩ Z).ncard : ℝ) ≤ (α / 2) * (N : ℝ) ^ (K - 1) := by
    calc
      (((⋂ e, E e) ∩ Z).ncard : ℝ)
          ≤ ∑ e : Edge K, (((E e \ E' e) ∩ Z).ncard : ℝ) := by exact_mod_cast hup_nat
      _ ≤ ∑ _e : Edge K, ((α / (2 * (K : ℝ))) * (N : ℝ) ^ (K - 1)) :=
          Finset.sum_le_sum fun e _ ↦ hdiff_le e
      _ = (Fintype.card (Edge K) : ℝ) * ((α / (2 * (K : ℝ))) * (N : ℝ) ^ (K - 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (K : ℝ) * ((α / (2 * (K : ℝ))) * (N : ℝ) ^ (K - 1)) := by rw [hcard_edge]
      _ = (α / 2) * (N : ℝ) ^ (K - 1) := by
          have hK_ne : (K : ℝ) ≠ 0 := by positivity
          field_simp [hK_ne]
  have hN_pow_pos : (0 : ℝ) < (N : ℝ) ^ (K - 1) := by positivity
  nlinarith

end FurstenbergKatznelson

end Finset

namespace Nat

/-- **Szemerédi's Theorem for All Lengths $k \ge 1$ via the Cube Theorem**: for every $k \ge 1$
and $\alpha > 0$, there exists $N_0 \ge 1$ such that for all $N \ge N_0$, every subset
$B \subseteq \{1, \dots, N\}$ with $|B| \ge \alpha N$ contains a $k$-term arithmetic progression
$a, a + \Delta, \dots, a + (k - 1)\Delta$ with $\Delta \ge 1$, derived under standard Lean axioms
by specializing `Finset.furstenberg_katznelson_cube` to $m = 1$. -/
theorem szemeredi_arithProg_of_cube {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 N → α * (N : ℝ) ≤ (B.card : ℝ) →
          ∃ a Δ : ℕ, 1 ≤ Δ ∧ ∀ t < k, a + t * Δ ∈ B := by
  obtain ⟨N₀, hN₀, hcube⟩ :=
    Finset.furstenberg_katznelson_cube (m := 1) (k := k) le_rfl hk hα
  refine ⟨N₀, hN₀, fun N hN B hB hdens ↦ ?_⟩
  let embed : ℕ → (Fin 1 → ℕ) := fun n _ ↦ n
  have hembed_inj : Function.Injective embed := fun n₁ n₂ h ↦ congrFun h 0
  let S : Finset (Fin 1 → ℕ) := B.image embed
  have hS_sub : S ⊆ Fintype.piFinset (fun _ : Fin 1 ↦ Finset.Icc 1 N) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    exact Fintype.mem_piFinset.mpr fun _ ↦ hB hn
  have hS_card : S.card = B.card := Finset.card_image_of_injective B hembed_inj
  have hS_dens : α * (N : ℝ) ^ 1 ≤ (S.card : ℝ) := by
    rw [pow_one, hS_card]
    exact hdens
  obtain ⟨a, Δ, hΔ, hap⟩ :=
    (Finset.hasHomotheticCube_one_iff_arithProg k S).mp (hcube N hN S hS_sub hS_dens)
  refine ⟨a, Δ, hΔ, fun t ht ↦ ?_⟩
  rcases Finset.mem_image.mp (hap t ht) with ⟨n, hn, hnEq⟩
  have hEq : n = a + t * Δ := by
    have h0 := congrFun hnEq 0
    dsimp only [embed] at h0
    linarith
  rwa [← hEq]

end Nat

