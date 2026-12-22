/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.Ring
public import PaperLib.RingTheory.UnimodularRow.BassStableRange

/-!
# Bass and Topological Stable Rank in Commutative Banach Algebras

Unimodular tuples, $\mathbb{N}\cup\{\infty\}$-valued Bass and topological stable ranks,
multiplicative algebra of invertible and reducible pairs, the Corach–Larotonda inequality
$\mathrm{bsr}(A) \le \mathrm{tsr}(A)$ for commutative Banach rings, and the Corach–Suárez
clopenness and path-lifting theorem for reducible pairs, reusing `Ring.HasStableRange`
(`PaperLib.RingTheory.UnimodularRow.BassStableRange`) and the rank-one/two predicates in
`PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.Ring`.

## Main declarations

* `Ring.IsUnimodularTuple`, `Ring.isUnimodularTuple_iff_ideal_span_eq_top`,
  `Ring.unimodularTupleSet`, `Ring.IsInvertibleTriple`, `Ring.IsReducibleTriple`,
  `Ring.hasStableRange_two_iff`, `Ring.bassStableRank`, `Ring.bassStableRank_le_iff`,
  `Ring.bassStableRank_eq_iff`, `Ring.hasStableRange_one_iff_hasBassStableRankOne`,
  `Ring.bassStableRank_eq_one_iff`, `Ring.bassStableRank_eq_two_iff`.
* `Ring.topologicalStableRank`, `Ring.dense_unimodularTupleSet_of_le`,
  `Ring.topologicalStableRank_le_iff`, `Ring.topologicalStableRank_eq_iff`,
  `Ring.topologicalStableRank_eq_one_iff_hasTopStableRankOne`,
  `Ring.topologicalStableRank_eq_two_iff_hasTopStableRankTwo`, `Ring.topologicalStableRank_congr`.
* `Ring.IsInvertiblePair.symm`, `Ring.IsInvertiblePair.mul_left`,
  `Ring.IsInvertiblePair.mul_right`, `Ring.IsInvertiblePair.of_mul_left`,
  `Ring.IsInvertiblePair.of_mul_right`, `Ring.IsInvertiblePair.of_isUnit_left`,
  `Ring.IsInvertiblePair.of_isUnit_right`, `Ring.IsReduciblePair.of_isUnit_left`,
  `Ring.IsReduciblePair.of_isUnit_right`, `Ring.IsReduciblePair.mul_left`,
  `Ring.isReduciblePair_prod_left`, `Ring.IsReduciblePair.of_mul_unit_left`,
  `Ring.IsUnimodularTuple.map`, `Ring.IsInvertiblePair.map`, `Ring.IsReduciblePair.map`,
  `Ring.IsInvertibleTriple.map`.
* `Ring.isOpen_unimodularTupleSet`, `Ring.hasStableRange_of_dense_unimodularTupleSet`,
  `Ring.bassStableRank_le_topologicalStableRank`, `Ring.reducibleSet`, `Ring.invertiblePairSet`,
  `Ring.isOpen_invertiblePairSet`, `Ring.isOpen_reducibleSet`,
  `Ring.isClopen_reducibleSet_subtype`, `Ring.isReduciblePair_apply_iff_of_isPreconnected`,
  `Ring.isReduciblePair_apply_iff_of_continuousOn_Icc`,
  `Ring.isReduciblePair_of_mem_closure_isUnit`.
* `Ring.bassStableRank_rat`, `Ring.bassStableRank_int`, `Ring.topologicalStableRank_real`,
  `Ring.topologicalStableRank_continuousMap_Icc`.
-/

@[expose] public section

open Set Topology

namespace Ring

private lemma sInf_nat_le_iff {P : ℕ → Prop} (hmono : ∀ {m n}, m ≤ n → P m → P n) {n : ℕ} :
    sInf {d : ℕ∞ | ∃ k : ℕ, d = k ∧ P k} ≤ n ↔ P n := by
  refine ⟨fun hle ↦ ?_, fun hn ↦ sInf_le ⟨n, rfl, hn⟩⟩
  have hne : ({d : ℕ∞ | ∃ k : ℕ, d = k ∧ P k}).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, sInf_empty] at hle
    exact (WithTop.coe_lt_top n).not_ge hle
  obtain ⟨m, hm_eq, hm⟩ := csInf_mem hne
  exact hmono (Nat.cast_le.mp (hm_eq ▸ hle)) hm

private lemma sInf_nat_eq_iff {P : ℕ → Prop} (hmono : ∀ {m n}, m ≤ n → P m → P n) {n : ℕ} :
    sInf {d : ℕ∞ | ∃ k : ℕ, d = k ∧ P k} = n ↔ P n ∧ ∀ m < n, ¬ P m := by
  refine ⟨fun heq ↦ ⟨(sInf_nat_le_iff hmono).mp heq.le, fun m hm hPm ↦ ?_⟩, fun ⟨hn, hmin⟩ ↦ ?_⟩
  · have hle : sInf {d : ℕ∞ | ∃ k : ℕ, d = k ∧ P k} ≤ m := (sInf_nat_le_iff hmono).mpr hPm
    rw [heq] at hle; exact hm.not_ge (Nat.cast_le.mp hle)
  · refine le_antisymm ((sInf_nat_le_iff hmono).mpr hn) (le_sInf ?_)
    rintro d ⟨m, rfl, hPm⟩
    exact Nat.cast_le.mpr (not_lt.mp fun hlt ↦ hmin m hlt hPm)

private lemma dense_preimage_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {s : Set Y} : Dense (e ⁻¹' s) ↔ Dense s :=
  ⟨fun hd ↦ by
    have hs : e.symm ⁻¹' (e ⁻¹' s) = s := by ext y; simp
    rw [← hs]; exact hd.preimage e.symm.isOpenMap,
   fun hd ↦ hd.preimage e.isOpenMap⟩

/-! ### Unimodular tuples, reducible triples, and Bass stable rank -/

section UnimodularTupleDef

variable {A : Type*} [CommRing A]

/-- An $n$-tuple $f : \mathrm{Fin}\,n \to A$ is *unimodular* if $\sum_i g_i f_i = 1$ for some
$g : \mathrm{Fin}\,n \to A$. -/
def IsUnimodularTuple {n : ℕ} (f : Fin n → A) : Prop :=
  ∃ g : Fin n → A, ∑ i, g i * f i = 1

lemma isUnimodularTuple_def {n : ℕ} (f : Fin n → A) :
    IsUnimodularTuple f = ∃ g : Fin n → A, ∑ i, g i * f i = 1 := rfl

@[simp, grind =]
lemma isUnimodularTuple_iff {n : ℕ} {f : Fin n → A} :
    IsUnimodularTuple f ↔ ∃ g : Fin n → A, ∑ i, g i * f i = 1 := Iff.rfl

/-- An $n$-tuple $f : \mathrm{Fin}\,n \to A$ is unimodular iff its entries generate $\top$. -/
theorem isUnimodularTuple_iff_ideal_span_eq_top {n : ℕ} {f : Fin n → A} :
    IsUnimodularTuple f ↔ Ideal.span (Set.range f) = ⊤ := by
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
  simp only [isUnimodularTuple_iff]

end UnimodularTupleDef

/-- The set $U_n(A)$ of all unimodular $n$-tuples in a commutative ring $A$. -/
def unimodularTupleSet (A : Type*) [CommRing A] (n : ℕ) : Set (Fin n → A) :=
  {f | IsUnimodularTuple f}

lemma unimodularTupleSet_def (A : Type*) [CommRing A] (n : ℕ) :
    unimodularTupleSet A n = {f | IsUnimodularTuple f} := rfl

section TuplesAndBassRank

variable {A : Type*} [CommRing A]

@[simp, grind =]
lemma mem_unimodularTupleSet_iff {n : ℕ} {f : Fin n → A} :
    f ∈ unimodularTupleSet A n ↔ IsUnimodularTuple f := Iff.rfl

lemma isUnimodularTuple_zero_iff {f : Fin 0 → A} : IsUnimodularTuple f ↔ Subsingleton A := by
  simp only [isUnimodularTuple_iff, Finset.univ_eq_empty, Finset.sum_empty, exists_const]
  exact ⟨fun h ↦ subsingleton_of_zero_eq_one h, fun _ ↦ Subsingleton.elim 0 1⟩

lemma isUnimodularTuple_one_iff {f : Fin 1 → A} : IsUnimodularTuple f ↔ IsUnit (f 0) := by
  simp only [isUnimodularTuple_iff, Fin.sum_univ_one]
  exact ⟨fun ⟨g, hg⟩ ↦ isUnit_iff_exists_inv'.mpr ⟨g 0, hg⟩,
    fun hu ↦ let ⟨g, hg⟩ := isUnit_iff_exists_inv'.mp hu; ⟨![g], hg⟩⟩

lemma isUnimodularTuple_two_iff {f : Fin 2 → A} :
    IsUnimodularTuple f ↔ IsInvertiblePair (f 0) (f 1) := by
  simp only [isUnimodularTuple_iff, isInvertiblePair_iff, Fin.sum_univ_two]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g 0, g 1, by simpa only [mul_comm] using hg⟩, fun ⟨g₁, g₂, hg⟩ ↦ ?_⟩
  exact ⟨![g₁, g₂], by simpa only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_comm] using hg⟩

/-- A triple $(f_1, f_2, f_3) \in A^3$ is *invertible* if $g_1 f_1 + g_2 f_2 + g_3 f_3 = 1$. -/
def IsInvertibleTriple (f₁ f₂ f₃ : A) : Prop := ∃ g₁ g₂ g₃ : A, g₁ * f₁ + g₂ * f₂ + g₃ * f₃ = 1

lemma isInvertibleTriple_def (f₁ f₂ f₃ : A) :
    IsInvertibleTriple f₁ f₂ f₃ = ∃ g₁ g₂ g₃ : A, g₁ * f₁ + g₂ * f₂ + g₃ * f₃ = 1 := rfl

@[simp, grind =]
lemma isInvertibleTriple_iff {f₁ f₂ f₃ : A} :
    IsInvertibleTriple f₁ f₂ f₃ ↔ ∃ g₁ g₂ g₃ : A, g₁ * f₁ + g₂ * f₂ + g₃ * f₃ = 1 := Iff.rfl

lemma isInvertibleTriple_iff_isUnimodularTuple {f₁ f₂ f₃ : A} :
    IsInvertibleTriple f₁ f₂ f₃ ↔ IsUnimodularTuple ![f₁, f₂, f₃] := by
  simp only [isInvertibleTriple_iff, isUnimodularTuple_iff, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  exact ⟨fun ⟨g₁, g₂, g₃, hg⟩ ↦ ⟨![g₁, g₂, g₃], by simpa using hg⟩,
    fun ⟨g, hg⟩ ↦ ⟨g 0, g 1, g 2, hg⟩⟩

/-- A triple $(f_1, f_2, f_3) \in A^3$ is *reducible* if $(f_1 + h_1 f_3, f_2 + h_2 f_3)$ is an
invertible pair for some $h_1, h_2 \in A$. -/
def IsReducibleTriple (f₁ f₂ f₃ : A) : Prop :=
  ∃ h₁ h₂ : A, IsInvertiblePair (f₁ + h₁ * f₃) (f₂ + h₂ * f₃)

lemma isReducibleTriple_def (f₁ f₂ f₃ : A) :
    IsReducibleTriple f₁ f₂ f₃ = ∃ h₁ h₂ : A, IsInvertiblePair (f₁ + h₁ * f₃) (f₂ + h₂ * f₃) := rfl

@[simp, grind =]
lemma isReducibleTriple_iff {f₁ f₂ f₃ : A} :
    IsReducibleTriple f₁ f₂ f₃ ↔ ∃ h₁ h₂ : A, IsInvertiblePair (f₁ + h₁ * f₃) (f₂ + h₂ * f₃) :=
  Iff.rfl

/-- Every reducible triple $(f_1, f_2, f_3)$ in a commutative ring $A$ is invertible. -/
theorem IsReducibleTriple.isInvertibleTriple {f₁ f₂ f₃ : A} (hred : IsReducibleTriple f₁ f₂ f₃) :
    IsInvertibleTriple f₁ f₂ f₃ :=
  let ⟨h₁, h₂, g₁, g₂, hg⟩ := hred; ⟨g₁, g₂, g₁ * h₁ + g₂ * h₂, by linear_combination hg⟩

/-- Over a commutative ring $A$, `Ring.HasStableRange 1 A` iff `Ring.HasBassStableRankOne A`. -/
theorem hasStableRange_one_iff_hasBassStableRankOne :
    HasStableRange 1 A ↔ HasBassStableRankOne A := by
  rw [hasStableRange_iff, hasBassStableRankOne_iff]
  refine ⟨fun h f₁ f₂ ⟨g₁, g₂, hg⟩ ↦ ?_, fun h a x b z hab ↦ ?_⟩
  · obtain ⟨y, u, hu⟩ := h ![f₁] ![g₁] f₂ g₂ (by simpa [dotProduct, mul_comm] using hg)
    exact ⟨y 0, isUnit_iff_exists_inv'.mpr ⟨u 0, by simpa [dotProduct] using hu⟩⟩
  · obtain ⟨y, hu⟩ := h (a 0) b ⟨x 0, z, by simpa [dotProduct, mul_comm] using hab⟩
    obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv'.mp hu
    exact ⟨![y], ![u], by simpa [dotProduct] using hu'⟩

/-- Over a commutative ring $A$, `Ring.HasStableRange 2 A` holds if and only if every invertible
triple in $A^3$ is reducible. -/
theorem hasStableRange_two_iff :
    HasStableRange 2 A ↔
      ∀ f₁ f₂ f₃ : A, IsInvertibleTriple f₁ f₂ f₃ → IsReducibleTriple f₁ f₂ f₃ := by
  rw [hasStableRange_iff]
  refine ⟨fun h f₁ f₂ f₃ ⟨g₁, g₂, g₃, hg⟩ ↦ ?_, fun h a x b z hab ↦ ?_⟩
  · obtain ⟨y, u, hu⟩ :=
      h ![f₁, f₂] ![g₁, g₂] f₃ g₃ (by simpa [dotProduct, Fin.sum_univ_two] using hg)
    exact ⟨y 0, y 1, u 0, u 1, by simpa [dotProduct, Fin.sum_univ_two, mul_comm] using hu⟩
  · obtain ⟨h₁, h₂, g₁, g₂, hg⟩ :=
      h (a 0) (a 1) b ⟨x 0, x 1, z, by simpa [dotProduct, Fin.sum_univ_two] using hab⟩
    exact ⟨![h₁, h₂], ![g₁, g₂], by simpa [dotProduct, Fin.sum_univ_two, mul_comm] using hg⟩

end TuplesAndBassRank

section BassStableRankValue

/-- The **Bass stable rank** $\mathrm{bsr}(R) \in \mathbb{N}\cup\{\infty\}$ of a semiring $R$,
defined as the least $n \in \mathbb{N}$ with `Ring.HasStableRange n R` (or $\infty$). -/
noncomputable def bassStableRank (R : Type*) [Semiring R] : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ n : ℕ, d = n ∧ HasStableRange n R}

lemma bassStableRank_def (R : Type*) [Semiring R] :
    bassStableRank R = sInf {d : ℕ∞ | ∃ n : ℕ, d = n ∧ HasStableRange n R} := rfl

/-- For a semiring $R$ and $n \in \mathbb{N}$, $\mathrm{bsr}(R) \le n$ iff `HasStableRange n R`. -/
theorem bassStableRank_le_iff {R : Type*} [Semiring R] {n : ℕ} :
    bassStableRank R ≤ n ↔ HasStableRange n R :=
  sInf_nat_le_iff fun hmn h ↦ @HasStableRange.mono R _ _ _ hmn h

/-- For any semiring $R$ and $n \in \mathbb{N}$, $\mathrm{bsr}(R) = n$ iff
`Ring.HasStableRange n R` holds and `Ring.HasStableRange m R` fails for all $m < n$. -/
theorem bassStableRank_eq_iff {R : Type*} [Semiring R] {n : ℕ} :
    bassStableRank R = n ↔ HasStableRange n R ∧ ∀ m < n, ¬ HasStableRange m R :=
  sInf_nat_eq_iff fun hmn h ↦ @HasStableRange.mono R _ _ _ hmn h

/-- For a nontrivial commutative ring $A$, $\mathrm{bsr}(A) = 1$ iff `HasBassStableRankOne A`. -/
theorem bassStableRank_eq_one_iff {A : Type*} [CommRing A] [Nontrivial A] :
    bassStableRank A = 1 ↔ HasBassStableRankOne A := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, bassStableRank_eq_iff,
    hasStableRange_one_iff_hasBassStableRankOne]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun m hm hsr ↦ ?_⟩⟩
  obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
  exact not_subsingleton A (hasStableRange_zero_iff.mp hsr)

/-- For a commutative ring $A$, $\mathrm{bsr}(A) = 2$ iff `HasStableRange 2 A` and not rank $1$. -/
theorem bassStableRank_eq_two_iff {A : Type*} [CommRing A] :
    bassStableRank A = 2 ↔ HasStableRange 2 A ∧ ¬ HasBassStableRankOne A := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, bassStableRank_eq_iff,
    ← hasStableRange_one_iff_hasBassStableRankOne]
  exact ⟨fun ⟨h2, hlt⟩ ↦ ⟨h2, hlt 1 (by omega)⟩,
    fun ⟨h2, h1⟩ ↦ ⟨h2, fun m hm hsr ↦ h1 (@HasStableRange.mono A _ m 1 (by omega) hsr)⟩⟩

end BassStableRankValue

/-! ### Topological stable rank -/

section TopologicalStableRank

/-- The **topological stable rank** $\mathrm{tsr}(A) \in \mathbb{N}\cup\{\infty\}$ of a normed
commutative ring $A$, defined as the least $n \in \mathbb{N}$ such that $U_n(A)$ is dense in
$A^n$ (or $\infty$). -/
noncomputable def topologicalStableRank (A : Type*) [NormedCommRing A] : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ n : ℕ, d = n ∧ Dense (unimodularTupleSet A n)}

lemma topologicalStableRank_def (A : Type*) [NormedCommRing A] :
    topologicalStableRank A =
      sInf {d : ℕ∞ | ∃ n : ℕ, d = n ∧ Dense (unimodularTupleSet A n)} := rfl

/-- Upward monotonicity of density of unimodular tuples: if $U_n(A)$ is dense in $A^n$ and
$n \le m$, then $U_m(A)$ is dense in $A^m$. -/
theorem dense_unimodularTupleSet_of_le {A : Type*} [NormedCommRing A] {n m : ℕ}
    (hd : Dense (unimodularTupleSet A n)) (hnm : n ≤ m) :
    Dense (unimodularTupleSet A m) := by
  rw [Metric.dense_iff] at hd ⊢
  intro f ε hε
  let f₀ : Fin n → A := fun i ↦ f (Fin.castLE hnm i)
  obtain ⟨g₀, hg₀_dist, c₀, hc₀⟩ := hd f₀ ε hε
  let f' : Fin m → A := fun k ↦ if hk : (k : ℕ) < n then g₀ ⟨k, hk⟩ else f k
  let c' : Fin m → A := fun k ↦ if hk : (k : ℕ) < n then c₀ ⟨k, hk⟩ else 0
  refine ⟨f', ?_, c', ?_⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro k; dsimp only [f']; split_ifs with hk
    · exact (dist_le_pi_dist g₀ f₀ ⟨k, hk⟩).trans_lt (Metric.mem_ball.mp hg₀_dist)
    · simpa only [dist_self] using hε
  · classical
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ (k : ℕ) < n)]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ ¬ (k : ℕ) < n), c' k * f' k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by simp [c', (Finset.mem_filter.mp hk).2]
    rw [hzero, add_zero, ← hc₀]
    refine Finset.sum_bij (fun k hk ↦ ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun i _ ↦ ⟨Fin.castLE hnm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
      (fun k hk ↦ by simp [c', f', (Finset.mem_filter.mp hk).2])

/-- For a normed commutative ring $A$ and $n \in \mathbb{N}$, $\mathrm{tsr}(A) \le n$ iff
$U_n(A)$ is dense in $A^n$. -/
theorem topologicalStableRank_le_iff {A : Type*} [NormedCommRing A] {n : ℕ} :
    topologicalStableRank A ≤ n ↔ Dense (unimodularTupleSet A n) :=
  sInf_nat_le_iff fun hmn hd ↦ dense_unimodularTupleSet_of_le hd hmn

/-- $\mathrm{tsr}(A) = n$ iff $U_n(A)$ is dense and $U_m(A)$ is not dense for any $m < n$. -/
theorem topologicalStableRank_eq_iff {A : Type*} [NormedCommRing A] {n : ℕ} :
    topologicalStableRank A = n ↔
      Dense (unimodularTupleSet A n) ∧ ∀ m < n, ¬ Dense (unimodularTupleSet A m) :=
  sInf_nat_eq_iff fun hmn hd ↦ dense_unimodularTupleSet_of_le hd hmn

private lemma dense_unimodularTupleSet_zero_iff {A : Type*} [NormedCommRing A] :
    Dense (unimodularTupleSet A 0) ↔ Subsingleton A := by
  refine ⟨fun hd ↦ let ⟨_, hf⟩ := hd.nonempty; isUnimodularTuple_zero_iff.mp hf, fun hsub ↦ ?_⟩
  have huniv : unimodularTupleSet A 0 = Set.univ := by
    ext f; rw [mem_unimodularTupleSet_iff, isUnimodularTuple_zero_iff]; simp [hsub]
  rw [huniv]; exact dense_univ

private lemma dense_unimodularTupleSet_one_iff {A : Type*} [NormedCommRing A] :
    Dense (unimodularTupleSet A 1) ↔ Dense {u : A | IsUnit u} := by
  let e : (Fin 1 → A) ≃ₜ A := Homeomorph.funUnique (Fin 1) A
  have hpre : unimodularTupleSet A 1 = e ⁻¹' {u : A | IsUnit u} := by
    ext f; rw [mem_unimodularTupleSet_iff, isUnimodularTuple_one_iff]; rfl
  rw [hpre]; exact dense_preimage_homeomorph e

private lemma dense_unimodularTupleSet_two_iff {A : Type*} [NormedCommRing A] :
    Dense (unimodularTupleSet A 2) ↔ Dense {p : A × A | IsInvertiblePair p.1 p.2} := by
  let e : (Fin 2 → A) ≃ₜ A × A :=
    { toFun := fun f ↦ (f 0, f 1), invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
      continuous_invFun := continuous_pi fun i ↦ by
        fin_cases i; exacts [continuous_fst, continuous_snd] }
  have hpre : unimodularTupleSet A 2 = e ⁻¹' {p : A × A | IsInvertiblePair p.1 p.2} := by
    ext f; rw [mem_unimodularTupleSet_iff, isUnimodularTuple_two_iff]; rfl
  rw [hpre]; exact dense_preimage_homeomorph e

/-- For a nontrivial `NormedCommRing` $A$, $\mathrm{tsr}(A) = 1$ iff `HasTopStableRankOne A`. -/
theorem topologicalStableRank_eq_one_iff_hasTopStableRankOne {A : Type*} [NormedCommRing A]
    [Nontrivial A] : topologicalStableRank A = 1 ↔ HasTopStableRankOne A := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, topologicalStableRank_eq_iff,
    dense_unimodularTupleSet_one_iff, hasTopStableRankOne_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun m hm hd ↦ ?_⟩⟩
  obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
  exact not_subsingleton A (dense_unimodularTupleSet_zero_iff.mp hd)

/-- For a normed commutative ring $A$, $\mathrm{tsr}(A) = 2$ iff `Ring.HasTopStableRankTwo A`. -/
theorem topologicalStableRank_eq_two_iff_hasTopStableRankTwo {A : Type*} [NormedCommRing A] :
    topologicalStableRank A = 2 ↔ HasTopStableRankTwo A := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, topologicalStableRank_eq_iff,
    dense_unimodularTupleSet_two_iff, hasTopStableRankTwo_iff, ← dense_unimodularTupleSet_one_iff]
  exact ⟨fun ⟨h2, hlt⟩ ↦ ⟨hlt 1 (by omega), h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h2, fun m hm hd ↦ h1 (dense_unimodularTupleSet_of_le hd (by omega))⟩⟩

/-- Topological stable rank is invariant under bicontinuous ring isomorphisms. -/
theorem topologicalStableRank_congr {A B : Type*} [NormedCommRing A] [NormedCommRing B]
    (e : A ≃+* B) (he : Continuous e) (he' : Continuous e.symm) :
    topologicalStableRank A = topologicalStableRank B := by
  have hdense : ∀ n : ℕ, Dense (unimodularTupleSet A n) ↔ Dense (unimodularTupleSet B n) := by
    intro n
    let E : (Fin n → A) ≃ₜ (Fin n → B) :=
      Homeomorph.piCongrRight fun _ ↦
        { toEquiv := e.toEquiv, continuous_toFun := he, continuous_invFun := he' }
    have hpre : unimodularTupleSet A n = E ⁻¹' unimodularTupleSet B n := by
      ext f
      simp only [Set.mem_preimage, mem_unimodularTupleSet_iff, isUnimodularTuple_iff]
      refine ⟨fun ⟨g, hg⟩ ↦ ⟨fun i ↦ e (g i), by simpa [E, map_sum, map_mul] using congrArg e hg⟩,
        fun ⟨g, hg⟩ ↦ ⟨fun i ↦ e.symm (g i),
          by simpa [E, map_sum, map_mul] using congrArg e.symm hg⟩⟩
    rw [hpre]; exact dense_preimage_homeomorph E
  simp only [topologicalStableRank_def, hdense]

end TopologicalStableRank

/-! ### Multiplicativity and functoriality of invertible and reducible pairs -/

section PairAlgebra

variable {A : Type*} [CommRing A]

/-- Symmetry of invertible pairs: if $(f_1, f_2)$ is invertible, then $(f_2, f_1)$ is invertible. -/
theorem IsInvertiblePair.symm {f₁ f₂ : A} (h : IsInvertiblePair f₁ f₂) : IsInvertiblePair f₂ f₁ :=
  let ⟨g₁, g₂, hg⟩ := h; ⟨g₂, g₁, by rw [add_comm]; exact hg⟩

/-- If $f$ is a unit, then $(f, g)$ is an invertible pair for every $g \in A$. -/
theorem IsInvertiblePair.of_isUnit_left {f g : A} (hf : IsUnit f) : IsInvertiblePair f g :=
  let ⟨u, hu⟩ := hf; ⟨↑u⁻¹, 0, by rw [← hu]; simp⟩

/-- If $g$ is a unit, then $(f, g)$ is an invertible pair for every $f \in A$. -/
theorem IsInvertiblePair.of_isUnit_right {f g : A} (hg : IsUnit g) : IsInvertiblePair f g :=
  (IsInvertiblePair.of_isUnit_left hg).symm

/-- Product closure in the first coordinate for invertible pairs. -/
theorem IsInvertiblePair.mul_left {f₁ f₂ g : A} (h₁ : IsInvertiblePair f₁ g)
    (h₂ : IsInvertiblePair f₂ g) : IsInvertiblePair (f₁ * f₂) g := by
  rcases h₁ with ⟨a₁, b₁, hab₁⟩; rcases h₂ with ⟨a₂, b₂, hab₂⟩
  refine ⟨a₁ * a₂, b₁ * f₂ * a₂ + f₁ * a₁ * b₂ + g * b₁ * b₂, ?_⟩
  calc f₁ * f₂ * (a₁ * a₂) + g * (b₁ * f₂ * a₂ + f₁ * a₁ * b₂ + g * b₁ * b₂)
      = (f₁ * a₁ + g * b₁) * (f₂ * a₂ + g * b₂) := by ring
    _ = 1 := by rw [hab₁, hab₂, one_mul]

/-- Product closure in the second coordinate for invertible pairs. -/
theorem IsInvertiblePair.mul_right {f g₁ g₂ : A} (h₁ : IsInvertiblePair f g₁)
    (h₂ : IsInvertiblePair f g₂) : IsInvertiblePair f (g₁ * g₂) :=
  (h₁.symm.mul_left h₂.symm).symm

/-- Left factor extraction: if $(f_1 f_2, g)$ is invertible, then $(f_1, g)$ is invertible. -/
theorem IsInvertiblePair.of_mul_left {f₁ f₂ g : A} (h : IsInvertiblePair (f₁ * f₂) g) :
    IsInvertiblePair f₁ g :=
  let ⟨a, b, hab⟩ := h; ⟨f₂ * a, b, by linear_combination hab⟩

/-- Right factor extraction: if $(f_1 f_2, g)$ is invertible, then $(f_2, g)$ is invertible. -/
theorem IsInvertiblePair.of_mul_right {f₁ f₂ g : A} (h : IsInvertiblePair (f₁ * f₂) g) :
    IsInvertiblePair f₂ g := by
  rw [mul_comm] at h; exact h.of_mul_left

/-- A product pair $(f_1 f_2, g)$ is invertible iff both $(f_1, g)$ and $(f_2, g)$ are. -/
theorem isInvertiblePair_mul_left_iff {f₁ f₂ g : A} :
    IsInvertiblePair (f₁ * f₂) g ↔ IsInvertiblePair f₁ g ∧ IsInvertiblePair f₂ g :=
  ⟨fun h ↦ ⟨h.of_mul_left, h.of_mul_right⟩, fun ⟨h₁, h₂⟩ ↦ h₁.mul_left h₂⟩

/-- A pair $(f, g_1 g_2)$ is invertible iff both $(f, g_1)$ and $(f, g_2)$ are. -/
theorem isInvertiblePair_mul_right_iff {f g₁ g₂ : A} :
    IsInvertiblePair f (g₁ * g₂) ↔ IsInvertiblePair f g₁ ∧ IsInvertiblePair f g₂ :=
  ⟨fun h ↦ ⟨h.symm.of_mul_left.symm, h.symm.of_mul_right.symm⟩, fun ⟨h₁, h₂⟩ ↦ h₁.mul_right h₂⟩

/-- If $f$ is a unit, then $(f, g)$ is a reducible pair for every $g \in A$. -/
theorem IsReduciblePair.of_isUnit_left {f g : A} (hf : IsUnit f) : IsReduciblePair f g :=
  ⟨0, by simpa using hf⟩

/-- If $g$ is a unit, then $(f, g)$ is a reducible pair for every $f \in A$. -/
theorem IsReduciblePair.of_isUnit_right {f g : A} (hg : IsUnit g) : IsReduciblePair f g := by
  obtain ⟨u, rfl⟩ := hg
  refine ⟨(1 - f) * ↑u⁻¹, ?_⟩
  rw [mul_assoc, Units.inv_mul, mul_one, add_sub_cancel]; exact isUnit_one

/-- Product closure in the first coordinate for reducible pairs. -/
theorem IsReduciblePair.mul_left {f₁ f₂ g : A} (h₁ : IsReduciblePair f₁ g)
    (h₂ : IsReduciblePair f₂ g) : IsReduciblePair (f₁ * f₂) g := by
  rcases h₁ with ⟨h₁, hu₁⟩; rcases h₂ with ⟨h₂, hu₂⟩
  refine ⟨f₁ * h₂ + h₁ * f₂ + h₁ * h₂ * g, ?_⟩
  have heq : f₁ * f₂ + (f₁ * h₂ + h₁ * f₂ + h₁ * h₂ * g) * g =
      (f₁ + h₁ * g) * (f₂ + h₂ * g) := by ring
  rw [heq]; exact hu₁.mul hu₂

/-- Finite-product closure of reducible pairs in the first coordinate. -/
theorem isReduciblePair_prod_left {ι : Type*} {s : Finset ι} {f : ι → A} {g : A}
    (h : ∀ i ∈ s, IsReduciblePair (f i) g) : IsReduciblePair (∏ i ∈ s, f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using IsReduciblePair.of_isUnit_left (g := g) isUnit_one
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    exact (h a (Finset.mem_insert_self a s)).mul_left
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Cancelling a unit factor on the left preserves reducibility. -/
theorem IsReduciblePair.of_mul_unit_left {u f g : A} (hu : IsUnit u)
    (h : IsReduciblePair (u * f) g) : IsReduciblePair f g := by
  obtain ⟨u₀, rfl⟩ := hu; rcases h with ⟨h₀, hv⟩
  refine ⟨↑u₀⁻¹ * h₀, ?_⟩
  have heq : f + ↑u₀⁻¹ * h₀ * g = ↑u₀⁻¹ * (↑u₀ * f + h₀ * g) := by
    rw [mul_add, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc]
  rw [heq]; exact u₀⁻¹.isUnit.mul hv

/-- Multiplying the first entry by a unit preserves and reflects reducibility. -/
theorem isReduciblePair_mul_left_iff_of_isUnit {u f g : A} (hu : IsUnit u) :
    IsReduciblePair (u * f) g ↔ IsReduciblePair f g :=
  ⟨fun h ↦ h.of_mul_unit_left hu, fun h ↦ (IsReduciblePair.of_isUnit_left hu).mul_left h⟩

/-- Ring homomorphisms preserve unimodular tuples. -/
theorem IsUnimodularTuple.map {B : Type*} [CommRing B] (φ : A →+* B) {n : ℕ} {f : Fin n → A}
    (h : IsUnimodularTuple f) : IsUnimodularTuple (φ ∘ f) :=
  let ⟨g, hg⟩ := h; ⟨φ ∘ g, by simpa [Function.comp_apply, map_sum, map_mul] using congrArg φ hg⟩

/-- Ring homomorphisms preserve invertible pairs. -/
theorem IsInvertiblePair.map {B : Type*} [CommRing B] (φ : A →+* B) {f₁ f₂ : A}
    (h : IsInvertiblePair f₁ f₂) : IsInvertiblePair (φ f₁) (φ f₂) :=
  let ⟨g₁, g₂, hg⟩ := h; ⟨φ g₁, φ g₂, by simpa [map_add, map_mul] using congrArg φ hg⟩

/-- Ring homomorphisms preserve reducible pairs. -/
theorem IsReduciblePair.map {B : Type*} [CommRing B] (φ : A →+* B) {f₁ f₂ : A}
    (h : IsReduciblePair f₁ f₂) : IsReduciblePair (φ f₁) (φ f₂) :=
  let ⟨h₀, hu⟩ := h; ⟨φ h₀, by simpa [map_add, map_mul] using hu.map φ⟩

/-- Ring homomorphisms preserve invertible triples. -/
theorem IsInvertibleTriple.map {B : Type*} [CommRing B] (φ : A →+* B) {f₁ f₂ f₃ : A}
    (h : IsInvertibleTriple f₁ f₂ f₃) : IsInvertibleTriple (φ f₁) (φ f₂) (φ f₃) :=
  let ⟨g₁, g₂, g₃, hg⟩ := h; ⟨φ g₁, φ g₂, φ g₃, by simpa [map_add, map_mul] using congrArg φ hg⟩

end PairAlgebra

/-! ### Banach-ring openness and the Corach–Larotonda theorem -/

section CorachLarotonda

variable {A : Type*} [NormedCommRing A] [CompleteSpace A]

/-- In a commutative Banach ring $A$, the set $U_n(A)$ of unimodular $n$-tuples is open. -/
theorem isOpen_unimodularTupleSet (n : ℕ) : IsOpen (unimodularTupleSet A n) := by
  rw [isOpen_iff_mem_nhds]
  intro f ⟨g, hg⟩
  let Φ : (Fin n → A) → A := fun f' ↦ ∑ i, g i * f' i
  have hopen : IsOpen (Φ ⁻¹' {u : A | IsUnit u}) := Units.isOpen.preimage (by fun_prop)
  have hmem : f ∈ Φ ⁻¹' {u : A | IsUnit u} := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Φ, hg]; exact isUnit_one
  refine Filter.mem_of_superset (hopen.mem_nhds hmem) fun f' ⟨u, hu⟩ ↦ ⟨fun i ↦ ↑u⁻¹ * g i, ?_⟩
  dsimp only [Φ] at hu
  calc ∑ i, ↑u⁻¹ * g i * f' i = ↑u⁻¹ * ∑ i, g i * f' i := by simp only [Finset.mul_sum, mul_assoc]
    _ = ↑u⁻¹ * ↑u := by rw [← hu]
    _ = 1 := Units.inv_mul u

/-- **Corach–Larotonda theorem (rank-$n$ form)**: in a commutative Banach ring $A$, density of
$U_n(A)$ in $A^n$ implies `Ring.HasStableRange n A`. -/
theorem hasStableRange_of_dense_unimodularTupleSet {n : ℕ}
    (hd : Dense (unimodularTupleSet A n)) : HasStableRange n A := by
  rw [hasStableRange_iff]
  intro a x b z hab
  let Ψ : (Fin n → A) → A := fun y ↦ (∑ i, y i * a i) + z * b
  have hopen : IsOpen (Ψ ⁻¹' {u : A | IsUnit u}) := Units.isOpen.preimage (by fun_prop)
  have hx : x ∈ Ψ ⁻¹' {u : A | IsUnit u} := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Ψ]; change IsUnit (x ⬝ᵥ a + z * b)
    rw [hab]; exact isUnit_one
  obtain ⟨y, ⟨u, hu⟩, ⟨w, hw⟩⟩ := hd.inter_open_nonempty _ hopen ⟨x, hx⟩
  dsimp only [Ψ] at hu
  refine ⟨fun i ↦ z * w i, fun i ↦ ↑u⁻¹ * y i, ?_⟩
  have hcalc : (∑ i, y i * (a i + z * w i * b)) = (u : A) := by
    calc ∑ i, y i * (a i + z * w i * b)
        = (∑ i, y i * a i) + (∑ i, w i * y i) * (z * b) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i, y i * a i) + z * b := by rw [hw, one_mul]
      _ = ↑u := hu.symm
  calc (fun i ↦ (↑u⁻¹ : A) * y i) ⬝ᵥ (fun i ↦ a i + z * w i * b)
      = ↑u⁻¹ * ∑ i, y i * (a i + z * w i * b) := by
          simp only [dotProduct, Finset.mul_sum, mul_assoc]
    _ = ↑u⁻¹ * ↑u := by rw [hcalc]
    _ = 1 := Units.inv_mul u

/-- **Corach–Larotonda inequality**: in every commutative Banach ring $A$,
$\mathrm{bsr}(A) \le \mathrm{tsr}(A)$. -/
theorem bassStableRank_le_topologicalStableRank :
    bassStableRank A ≤ topologicalStableRank A := by
  rw [topologicalStableRank_def]
  refine le_sInf ?_
  rintro d ⟨n, rfl, hd⟩
  exact bassStableRank_le_iff.mpr (hasStableRange_of_dense_unimodularTupleSet hd)

end CorachLarotonda

/-! ### Corach–Suárez clopenness lemma and path lifting -/

section CorachSuarezSets

variable {A : Type*} [CommRing A]

/-- For a fixed $g \in A$, the set $\{f \in A : (f, g) \text{ is reducible}\}$. -/
def reducibleSet (g : A) : Set A := {f : A | IsReduciblePair f g}

lemma reducibleSet_def (g : A) : reducibleSet g = {f : A | IsReduciblePair f g} := rfl

@[simp, grind =]
lemma mem_reducibleSet_iff {g f : A} : f ∈ reducibleSet g ↔ IsReduciblePair f g := Iff.rfl

/-- For a fixed $g \in A$, the set $\{f \in A : (f, g) \text{ is invertible}\}$. -/
def invertiblePairSet (g : A) : Set A := {f : A | IsInvertiblePair f g}

lemma invertiblePairSet_def (g : A) : invertiblePairSet g = {f : A | IsInvertiblePair f g} := rfl

@[simp, grind =]
lemma mem_invertiblePairSet_iff {g f : A} : f ∈ invertiblePairSet g ↔ IsInvertiblePair f g :=
  Iff.rfl

/-- Every element of `Ring.reducibleSet g` belongs to `Ring.invertiblePairSet g`. -/
theorem reducibleSet_subset_invertiblePairSet (g : A) :
    reducibleSet g ⊆ invertiblePairSet g := fun _ h ↦ h.isInvertiblePair

end CorachSuarezSets

section CorachSuarez

variable {A : Type*} [NormedCommRing A] [CompleteSpace A]

/-- In a commutative Banach ring $A$, `Ring.invertiblePairSet g` is open for every $g \in A$. -/
theorem isOpen_invertiblePairSet (g : A) : IsOpen (invertiblePairSet g) := by
  let ι : A → (Fin 2 → A) := fun f ↦ ![f, g]
  have hι : Continuous ι := continuous_pi fun i ↦ by
    fin_cases i; exacts [continuous_id, continuous_const]
  have heq : invertiblePairSet g = ι ⁻¹' unimodularTupleSet A 2 := by
    ext f; rw [mem_invertiblePairSet_iff, Set.mem_preimage, mem_unimodularTupleSet_iff,
      isUnimodularTuple_two_iff]; rfl
  rw [heq]; exact (isOpen_unimodularTupleSet 2).preimage hι

/-- In a commutative Banach ring $A$, `Ring.reducibleSet g` is open for every $g \in A$. -/
theorem isOpen_reducibleSet (g : A) : IsOpen (reducibleSet g) := by
  have heq : reducibleSet g = ⋃ h : A, (fun f : A ↦ f + h * g) ⁻¹' {u : A | IsUnit u} := by
    ext f; simp [isReduciblePair_iff]
  rw [heq]; exact isOpen_iUnion fun h ↦ Units.isOpen.preimage (continuous_id.add continuous_const)

/-- **Corach–Suárez clopenness lemma**: in a commutative Banach ring $A$, for every $g \in A$,
the reducible locus $\{f : (f, g) \text{ is reducible}\}$ is clopen in
$\{f \in A : (f, g) \text{ is invertible}\}$. -/
theorem isClopen_reducibleSet_subtype (g : A) :
    IsClopen {x : {f : A // IsInvertiblePair f g} | IsReduciblePair x.val g} := by
  refine ⟨?_, (isOpen_reducibleSet g).preimage continuous_subtypeVal⟩
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  rcases x.property with ⟨a, b, hab⟩
  let W : {f : A // IsInvertiblePair f g} → A := fun y ↦ 1 + a * (y.val - x.val)
  have hopen : IsOpen (W ⁻¹' {u : A | IsUnit u}) := Units.isOpen.preimage (by fun_prop)
  have hxW : x ∈ W ⁻¹' {u : A | IsUnit u} := by
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, W, sub_self, mul_zero, add_zero]
    exact isUnit_one
  refine Filter.mem_of_superset (hopen.mem_nhds hxW) fun y ⟨w, hw⟩ ⟨h, u, hu⟩ ↦ hx ?_
  dsimp only [W] at hw
  refine ⟨↑w⁻¹ * (b * (y.val - x.val) + h), ?_⟩
  have hident : x.val * ↑w + b * (y.val - x.val) * g = y.val := by
    rw [hw]; linear_combination (y.val - x.val) * hab
  have heq : x.val + ↑w⁻¹ * (b * (y.val - x.val) + h) * g = ↑w⁻¹ * ↑u := by
    calc x.val + ↑w⁻¹ * (b * (y.val - x.val) + h) * g
        = ↑w⁻¹ * ↑w * x.val + ↑w⁻¹ * (b * (y.val - x.val) + h) * g := by rw [Units.inv_mul, one_mul]
      _ = ↑w⁻¹ * (x.val * ↑w + b * (y.val - x.val) * g + h * g) := by ring
      _ = ↑w⁻¹ * (y.val + h * g) := by rw [hident]
      _ = ↑w⁻¹ * ↑u := by rw [hu]
  rw [heq]; exact (w⁻¹ * u).isUnit

/-- **Corach–Suárez path lifting on preconnected sets**: if $\varphi : X \to A$ is continuous on a
preconnected set $S$ and $(\varphi(t), g)$ is invertible for all $t \in S$, then reducibility of
$(\varphi(t), g)$ is constant on $S$. -/
theorem isReduciblePair_apply_iff_of_isPreconnected {X : Type*} [TopologicalSpace X] {g : A}
    {S : Set X} {φ : X → A} (hS : IsPreconnected S) (hφ : ContinuousOn φ S)
    (hinv : ∀ t ∈ S, IsInvertiblePair (φ t) g) {s t : X} (hs : s ∈ S) (ht : t ∈ S) :
    IsReduciblePair (φ s) g ↔ IsReduciblePair (φ t) g := by
  let ψ : S → {f : A // IsInvertiblePair f g} := fun x ↦ ⟨φ x.val, hinv x.val x.property⟩
  let T : Set S := ψ ⁻¹' {x : {f : A // IsInvertiblePair f g} | IsReduciblePair x.val g}
  have hclopen : IsClopen T :=
    (isClopen_reducibleSet_subtype g).preimage (hφ.domRestrict.subtype_mk _)
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  rcases isClopen_iff.mp hclopen with hempty | huniv
  · exact iff_of_false
      (fun h ↦ by have h' : (⟨s, hs⟩ : S) ∈ T := h; rw [hempty] at h'; exact h')
      (fun h ↦ by have h' : (⟨t, ht⟩ : S) ∈ T := h; rw [hempty] at h'; exact h')
  · exact iff_of_true
      (show (⟨s, hs⟩ : S) ∈ T by rw [huniv]; trivial)
      (show (⟨t, ht⟩ : S) ∈ T by rw [huniv]; trivial)

/-- **Corach–Suárez path lifting on intervals**: if $\varphi : \mathbb{R} \to A$ is continuous on
$[a, b]$ ($a \le b$) and $(\varphi(t), g)$ is invertible for all $t \in [a, b]$, then
$(\varphi(a), g)$ is reducible iff $(\varphi(b), g)$ is reducible. -/
theorem isReduciblePair_apply_iff_of_continuousOn_Icc {g : A} {φ : ℝ → A} {a b : ℝ}
    (hab : a ≤ b) (hφ : ContinuousOn φ (Set.Icc a b))
    (hinv : ∀ t ∈ Set.Icc a b, IsInvertiblePair (φ t) g) :
    IsReduciblePair (φ a) g ↔ IsReduciblePair (φ b) g :=
  isReduciblePair_apply_iff_of_isPreconnected isPreconnected_Icc hφ hinv
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)

/-- In a commutative Banach ring $A$, if $(u, g)$ is invertible and $u \in \overline{A^\times}$,
then $(u, g)$ is reducible. -/
theorem isReduciblePair_of_mem_closure_isUnit {u g : A} (hinv : IsInvertiblePair u g)
    (hmem : u ∈ closure {v : A | IsUnit v}) : IsReduciblePair u g := by
  have hcl : (⟨u, hinv⟩ : {f : A // IsInvertiblePair f g}) ∈
      closure {y : {f : A // IsInvertiblePair f g} | IsReduciblePair y.val g} := by
    rw [mem_closure_iff]
    intro U hU huU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨v, ⟨hvV, hv_inv⟩, hv_unit⟩ := mem_closure_iff.mp hmem
      (V ∩ invertiblePairSet g) (hV.inter (isOpen_invertiblePairSet g)) ⟨huU, hinv⟩
    exact ⟨⟨v, hv_inv⟩, hvV, IsReduciblePair.of_isUnit_left hv_unit⟩
  exact (isClopen_reducibleSet_subtype g).isClosed.closure_subset hcl

end CorachSuarez

/-! ### Nontrivial witnesses -/

section Witnesses

/-- Positive witness for `Ring.IsUnimodularTuple` on $\mathbb{Z}$: $(2, 5)$ is unimodular. -/
theorem isUnimodularTuple_two_five_int : IsUnimodularTuple (![2, 5] : Fin 2 → ℤ) :=
  isUnimodularTuple_two_iff.mpr isInvertiblePair_two_five_int

/-- Negative witness for `Ring.IsUnimodularTuple` on $\mathbb{Z}$: $(2, 4)$ is not unimodular. -/
theorem not_isUnimodularTuple_two_four_int : ¬ IsUnimodularTuple (![2, 4] : Fin 2 → ℤ) :=
  fun h ↦ not_isInvertiblePair_two_four_int (isUnimodularTuple_two_iff.mp h)

/-- Positive witness for `Ring.IsInvertibleTriple` on $\mathbb{Z}$: $(2, 3, 5)$ is invertible. -/
theorem isInvertibleTriple_two_three_five_int : IsInvertibleTriple (2 : ℤ) 3 5 :=
  ⟨-1, 1, 0, by norm_num⟩

/-- Negative witness on $\mathbb{Z}$: $(2, 4, 6)$ is not an invertible triple. -/
theorem not_isInvertibleTriple_two_four_six_int : ¬ IsInvertibleTriple (2 : ℤ) 4 6 := by
  rintro ⟨_, _, _, h⟩; omega

/-- Positive witness for `Ring.IsReducibleTriple` on $\mathbb{Z}$: $(2, 3, 5)$ is reducible. -/
theorem isReducibleTriple_two_three_five_int : IsReducibleTriple (2 : ℤ) 3 5 :=
  (hasStableRange_two_iff.mp hasStableRange_two_int) 2 3 5 isInvertibleTriple_two_three_five_int

/-- Negative witness for `Ring.IsReducibleTriple` on $\mathbb{Z}$: $(2, 4, 6)$ is not reducible. -/
theorem not_isReducibleTriple_two_four_six_int : ¬ IsReducibleTriple (2 : ℤ) 4 6 :=
  fun h ↦ not_isInvertibleTriple_two_four_six_int h.isInvertibleTriple

/-- The field of rational numbers has Bass stable rank $\mathrm{bsr}(\mathbb{Q}) = 1$. -/
theorem bassStableRank_rat : bassStableRank ℚ = 1 :=
  bassStableRank_eq_one_iff.mpr hasBassStableRankOne_rat

/-- The ring of integers has Bass stable rank $\mathrm{bsr}(\mathbb{Z}) = 2$. -/
theorem bassStableRank_int : bassStableRank ℤ = 2 :=
  bassStableRank_eq_two_iff.mpr ⟨hasStableRange_two_and_not_one_int.1, not_hasBassStableRankOne_int⟩

/-- The real field has topological stable rank $\mathrm{tsr}(\mathbb{R}) = 1$. -/
theorem topologicalStableRank_real : topologicalStableRank ℝ = 1 :=
  topologicalStableRank_eq_one_iff_hasTopStableRankOne.mpr hasTopStableRankOne_real

/-- The real Banach algebra $C([0, 1], \mathbb{R})$ has topological stable rank $2$. -/
theorem topologicalStableRank_continuousMap_Icc :
    topologicalStableRank C(Set.Icc (0 : ℝ) 1, ℝ) = 2 := by
  let φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (-1 : ℝ) 1 :=
    { toFun := fun t ↦ ⟨2 * t.val - 1, ⟨by linarith [t.property.1], by linarith [t.property.2]⟩⟩
      invFun := fun s ↦ ⟨(s.val + 1) / 2, ⟨by linarith [s.property.1], by linarith [s.property.2]⟩⟩
      left_inv := fun t ↦ Subtype.ext (by ring)
      right_inv := fun s ↦ Subtype.ext (by ring)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e : C(Set.Icc (0 : ℝ) 1, ℝ) ≃+* C(Set.Icc (-1 : ℝ) 1, ℝ) :=
    { toFun := fun f ↦ f.comp ⟨φ.symm, φ.symm.continuous⟩
      invFun := fun g ↦ g.comp ⟨φ, φ.continuous⟩
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun g ↦ by ext x; simp
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hcomp : ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
      [CompactSpace Y] (ψ : C(X, Y)), Continuous (fun f : C(Y, ℝ) ↦ f.comp ψ) := fun ψ ↦
    LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun f g ↦ by
      rw [NNReal.coe_one, one_mul]
      exact (ContinuousMap.dist_le dist_nonneg).mpr fun x ↦ ContinuousMap.dist_apply_le_dist (ψ x))
  rw [topologicalStableRank_congr e (hcomp _) (hcomp _),
    topologicalStableRank_eq_two_iff_hasTopStableRankTwo]
  exact hasTopStableRankTwo_continuousMap_Icc

end Witnesses

end Ring
