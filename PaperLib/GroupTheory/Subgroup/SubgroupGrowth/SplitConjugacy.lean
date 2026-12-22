module

public import PaperLib.GroupTheory.Subgroup.SubgroupGrowth.NilpotentPolynomial

import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Fixed-Point-Free Splitting, Conjugacy, and Partial Central Cyclic Series

This module establishes the elementary finite-abelian splitting and conjugacy lemma for nilpotent
quotients under a fixed-point-free automorphism
(`PaperLib.nilpotent_quotient_splitting_and_conjugacy`),
its multi-step filtered version with self-normalization
(`PaperLib.multi_step_splitting_and_conjugacy`), and a composable `SegmentCentralCyclicSeries`
interface for gluing central cyclic series across normal filtrations.

## Main declarations

* `PaperLib.nilpotent_quotient_splitting_and_conjugacy`: if `W ◁ E` is finite abelian,
  `commutator E` centralizes `W`, `E ⧸ W` is nilpotent, and some `x : E` acts fixed-point-freely
  on `W`, then `W` has a complement in `E` and any two complements are `W`-conjugate.
* `PaperLib.multi_step_splitting_and_conjugacy`: filtered multi-step existence, conjugacy, and
  self-normalization of complements.
* `PaperLib.SegmentCentralCyclicSeries`, `PaperLib.SegmentCentralCyclicSeries.append`,
  `PaperLib.SegmentCentralCyclicSeries.toCentralCyclicSeries`,
  `PaperLib.fg_and_isNilpotent_of_centralCyclicSeries`.

## References

* D. Segal, *Words: Notes on Verbal Width in Groups*, LMS Lecture Note Series 361,
  Cambridge Univ. Press, 2009, Ch. 4.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., GTM 80, Springer, 1996,
  Section 5.2 & Ch. 9.
-/

public section

open scoped commutatorElement Pointwise

namespace PaperLib

section PartialSeries

private lemma mem_sup_of_normal {G : Type*} [Group G] {H N : Subgroup G} [N.Normal]
    {x : G} (hx : x ∈ H ⊔ N) : ∃ h ∈ H, ∃ n ∈ N, h * n = x := by
  have hx' : x ∈ (H : Set G) * (N : Set G) := by
    rw [← Subgroup.mul_normal H N]; exact hx
  exact Set.mem_mul.mp hx'

/-- A segmented `G`-central cyclic series from a normal subgroup `lo` up to `hi` of length `r`. -/
structure SegmentCentralCyclicSeries (G : Type*) [Group G] (lo hi : Subgroup G) (r : ℕ) where
  /-- Filtration subgroups `lo = sub 0 ≤ sub 1 ≤ ⋯ ≤ sub r = hi`. -/
  sub : Fin (r + 1) → Subgroup G
  /-- Cyclic generators for successive quotients `sub (j + 1) / sub j`. -/
  gen : Fin r → G
  /-- Bottom subgroup equals `lo`. -/
  bot_eq : sub 0 = lo
  /-- Top subgroup equals `hi`. -/
  top_eq : sub (Fin.last r) = hi
  /-- Monotonicity of the filtration. -/
  mono : ∀ j : Fin r, sub j.castSucc ≤ sub j.succ
  /-- Every subgroup in the filtration is normal in `G`. -/
  normal : ∀ j : Fin (r + 1), (sub j).Normal
  /-- Each quotient `sub (j + 1) / sub j` is central in `G`. -/
  central : ∀ j : Fin r, ∀ x ∈ sub j.succ, ∀ g : G, ⁅x, g⁆ ∈ sub j.castSucc
  /-- Each generator lies in the upper subgroup of its step. -/
  gen_mem : ∀ j : Fin r, gen j ∈ sub j.succ
  /-- Each step is generated over the previous subgroup by powers of `gen j`. -/
  gen_cover : ∀ j : Fin r, ∀ x ∈ sub j.succ, ∃ u ∈ sub j.castSucc, ∃ k : ℤ, x = u * gen j ^ k

/-- The bottom subgroup of a segmented central cyclic series equals `lo`. -/
@[simp] theorem SegmentCentralCyclicSeries.sub_zero {G : Type*} [Group G] {lo hi : Subgroup G}
    {r : ℕ} (s : SegmentCentralCyclicSeries G lo hi r) : s.sub 0 = lo :=
  s.bot_eq

/-- The top subgroup of a segmented central cyclic series equals `hi`. -/
@[simp] theorem SegmentCentralCyclicSeries.sub_last {G : Type*} [Group G] {lo hi : Subgroup G}
    {r : ℕ} (s : SegmentCentralCyclicSeries G lo hi r) : s.sub (Fin.last r) = hi :=
  s.top_eq

/-- Concatenation of two adjacent segmented central cyclic series `A ≤ B` and `B ≤ C`. -/
def SegmentCentralCyclicSeries.append {G : Type*} [Group G] {A B C : Subgroup G} {r₁ r₂ : ℕ}
    (s₁ : SegmentCentralCyclicSeries G A B r₁)
    (s₂ : SegmentCentralCyclicSeries G B C r₂) :
    SegmentCentralCyclicSeries G A C (r₁ + r₂) where
  sub := fun i ↦
    if h : i.val ≤ r₁ then s₁.sub ⟨i.val, Nat.lt_succ_of_le h⟩
    else s₂.sub ⟨i.val - r₁, by omega⟩
  gen := fun j ↦
    if h : j.val < r₁ then s₁.gen ⟨j.val, h⟩
    else s₂.gen ⟨j.val - r₁, by omega⟩
  bot_eq := by simp [s₁.bot_eq]
  top_eq := by
    by_cases hr₂ : r₂ = 0
    · subst hr₂
      have h1 : (Fin.last (r₁ + 0)).val ≤ r₁ := by simp
      simp only [h1, ↓reduceDIte]
      have hlast : (⟨(Fin.last (r₁ + 0)).val, Nat.lt_succ_of_le h1⟩ : Fin (r₁ + 1)) = Fin.last r₁ :=
        by ext; simp
      rw [hlast, s₁.top_eq, ← s₂.bot_eq]
      have h0 : (0 : Fin (0 + 1)) = Fin.last 0 := by ext; simp
      rw [h0, s₂.top_eq]
    · have hnot : ¬ (Fin.last (r₁ + r₂)).val ≤ r₁ := by simp; omega
      simp only [hnot, ↓reduceDIte]
      have hlast : (⟨(Fin.last (r₁ + r₂)).val - r₁, by omega⟩ : Fin (r₂ + 1)) = Fin.last r₂ := by
        ext; simp
      rw [hlast, s₂.top_eq]
  mono := fun j ↦ by
    by_cases h : j.val < r₁
    · have h1 : j.castSucc.val ≤ r₁ := by simp; omega
      have h2 : j.succ.val ≤ r₁ := by simp; omega
      simp only [h1, h2, ↓reduceDIte]
      exact s₁.mono ⟨j.val, h⟩
    · by_cases heq : j.val = r₁
      · have h1 : j.castSucc.val ≤ r₁ := by simp; omega
        have h2 : ¬ j.succ.val ≤ r₁ := by simp; omega
        simp only [h1, h2, ↓reduceDIte]
        have hl : (⟨j.castSucc.val, Nat.lt_succ_of_le h1⟩ : Fin (r₁ + 1)) = Fin.last r₁ := by
          ext; simp [heq]
        have hs : (⟨j.succ.val - r₁, by omega⟩ : Fin (r₂ + 1)) = (⟨0, by omega⟩ : Fin r₂).succ := by
          ext; simp [heq]
        have hstep := s₂.mono ⟨0, by omega⟩
        have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le r₂)⟩ : Fin (r₂ + 1)) = 0 := rfl
        rw [Fin.castSucc_mk, h0, s₂.bot_eq] at hstep
        rw [hl, s₁.top_eq, hs]
        exact hstep
      · have h1 : ¬ j.castSucc.val ≤ r₁ := by simp; omega
        have h2 : ¬ j.succ.val ≤ r₁ := by simp; omega
        simp only [h1, h2, ↓reduceDIte]
        have hc : (⟨j.castSucc.val - r₁, by omega⟩ : Fin (r₂ + 1)) =
            (⟨j.val - r₁, by omega⟩ : Fin r₂).castSucc := by ext; simp
        have hs : (⟨j.succ.val - r₁, by omega⟩ : Fin (r₂ + 1)) =
            (⟨j.val - r₁, by omega⟩ : Fin r₂).succ := by ext; simp; omega
        rw [hc, hs]
        exact s₂.mono ⟨j.val - r₁, by omega⟩
  normal := fun i ↦ by
    by_cases h : i.val ≤ r₁
    · simp only [h, ↓reduceDIte]; exact s₁.normal _
    · simp only [h, ↓reduceDIte]; exact s₂.normal _
  central := fun j x hx g ↦ by
    by_cases h : j.val < r₁
    · have h1 : j.castSucc.val ≤ r₁ := by simp; omega
      have h2 : j.succ.val ≤ r₁ := by simp; omega
      simp only [h1, h2, ↓reduceDIte] at hx ⊢
      exact s₁.central ⟨j.val, h⟩ x hx g
    · by_cases heq : j.val = r₁
      · have h1 : j.castSucc.val ≤ r₁ := by simp; omega
        have h2 : ¬ j.succ.val ≤ r₁ := by simp; omega
        simp only [h1, h2, ↓reduceDIte] at hx ⊢
        have hl : (⟨j.castSucc.val, Nat.lt_succ_of_le h1⟩ : Fin (r₁ + 1)) = Fin.last r₁ := by
          ext; simp [heq]
        have hs : (⟨j.succ.val - r₁, by omega⟩ : Fin (r₂ + 1)) = (⟨0, by omega⟩ : Fin r₂).succ := by
          ext; simp [heq]
        rw [hl, s₁.top_eq, ← s₂.bot_eq]
        rw [hs] at hx
        exact s₂.central ⟨0, by omega⟩ x hx g
      · have h1 : ¬ j.castSucc.val ≤ r₁ := by simp; omega
        have h2 : ¬ j.succ.val ≤ r₁ := by simp; omega
        simp only [h1, h2, ↓reduceDIte] at hx ⊢
        have hc : (⟨j.castSucc.val - r₁, by omega⟩ : Fin (r₂ + 1)) =
            (⟨j.val - r₁, by omega⟩ : Fin r₂).castSucc := by ext; simp
        have hs : (⟨j.succ.val - r₁, by omega⟩ : Fin (r₂ + 1)) =
            (⟨j.val - r₁, by omega⟩ : Fin r₂).succ := by ext; simp; omega
        rw [hc]; rw [hs] at hx
        exact s₂.central ⟨j.val - r₁, by omega⟩ x hx g
  gen_mem := fun j ↦ by
    by_cases h : j.val < r₁
    · have h2 : j.succ.val ≤ r₁ := by simp; omega
      simp only [h, h2, ↓reduceDIte]
      exact s₁.gen_mem ⟨j.val, h⟩
    · have h2 : ¬ j.succ.val ≤ r₁ := by simp; omega
      simp only [h, h2, ↓reduceDIte]
      have hs : (⟨j.succ.val - r₁, by omega⟩ : Fin (r₂ + 1)) =
          (⟨j.val - r₁, by omega⟩ : Fin r₂).succ := by ext; simp; omega
      rw [hs]
      exact s₂.gen_mem ⟨j.val - r₁, by omega⟩
  gen_cover := fun j x hx ↦ by
    by_cases h : j.val < r₁
    · have h1 : j.castSucc.val ≤ r₁ := by simp; omega
      have h2 : j.succ.val ≤ r₁ := by simp; omega
      simp only [h, h1, h2, ↓reduceDIte] at hx ⊢
      exact s₁.gen_cover ⟨j.val, h⟩ x hx
    · by_cases heq : j.val = r₁
      · have h1 : j.castSucc.val ≤ r₁ := by simp; omega
        have h2 : ¬ j.succ.val ≤ r₁ := by simp; omega
        simp only [h, h1, h2, ↓reduceDIte] at hx ⊢
        have hl : (⟨j.castSucc.val, Nat.lt_succ_of_le h1⟩ : Fin (r₁ + 1)) = Fin.last r₁ := by
          ext; simp [heq]
        have hs : (⟨j.succ.val - r₁, by omega⟩ : Fin (r₂ + 1)) = (⟨0, by omega⟩ : Fin r₂).succ := by
          ext; simp [heq]
        have hj0 : (⟨j.val - r₁, by omega⟩ : Fin r₂) = ⟨0, by omega⟩ := by ext; simp [heq]
        rw [hs] at hx
        obtain ⟨u, hu, k, hk⟩ := s₂.gen_cover ⟨0, by omega⟩ x hx
        have h0 : (⟨0, Nat.lt_succ_of_le (Nat.zero_le r₂)⟩ : Fin (r₂ + 1)) = 0 := rfl
        rw [Fin.castSucc_mk, h0, s₂.bot_eq] at hu
        exact ⟨u, by rw [hl, s₁.top_eq]; exact hu, k, by rw [hj0]; exact hk⟩
      · have h1 : ¬ j.castSucc.val ≤ r₁ := by simp; omega
        have h2 : ¬ j.succ.val ≤ r₁ := by simp; omega
        simp only [h, h1, h2, ↓reduceDIte] at hx ⊢
        have hc : (⟨j.castSucc.val - r₁, by omega⟩ : Fin (r₂ + 1)) =
            (⟨j.val - r₁, by omega⟩ : Fin r₂).castSucc := by ext; simp
        have hs : (⟨j.succ.val - r₁, by omega⟩ : Fin (r₂ + 1)) =
            (⟨j.val - r₁, by omega⟩ : Fin r₂).succ := by ext; simp; omega
        rw [hc]; rw [hs] at hx
        exact s₂.gen_cover ⟨j.val - r₁, by omega⟩ x hx

/-- At index `r₁`, the appended segmented series passes through the intermediate subgroup `B`. -/
theorem SegmentCentralCyclicSeries.append_sub_mid {G : Type*} [Group G] {A B C : Subgroup G}
    {r₁ r₂ : ℕ} (s₁ : SegmentCentralCyclicSeries G A B r₁)
    (s₂ : SegmentCentralCyclicSeries G B C r₂) :
    (s₁.append s₂).sub ⟨r₁, by omega⟩ = B := by
  simp only [SegmentCentralCyclicSeries.append, le_refl, ↓reduceDIte]
  exact s₁.top_eq

/-- Convert a full segmented central cyclic series from `⊥` to `⊤` into a `CentralCyclicSeries`. -/
def SegmentCentralCyclicSeries.toCentralCyclicSeries {G : Type*} [Group G] {r : ℕ}
    (s : SegmentCentralCyclicSeries G ⊥ ⊤ r) : CentralCyclicSeries G r where
  sub := s.sub
  gen := s.gen
  bot_eq := s.bot_eq
  top_eq := s.top_eq
  mono := s.mono
  normal := s.normal
  central := s.central
  gen_mem := s.gen_mem
  gen_cover := s.gen_cover

/-- If `G ⧸ B` is nilpotent and `B / A` has a `G`-central cyclic series, then `G ⧸ A` is
nilpotent. -/
theorem isNilpotent_quotient_of_segment {G : Type*} [Group G] {A B : Subgroup G}
    [A.Normal] [B.Normal] {r : ℕ} (s : SegmentCentralCyclicSeries G A B r)
    (hB : Group.IsNilpotent (G ⧸ B)) : Group.IsNilpotent (G ⧸ A) := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries] at hB ⊢
  obtain ⟨n, hn⟩ := hB
  have hle_B : Subgroup.lowerCentralSeries (⊤ : Subgroup G) n ≤ B := by
    have hmap : (Subgroup.lowerCentralSeries (⊤ : Subgroup G) n).map (QuotientGroup.mk' B) =
        Subgroup.lowerCentralSeries (⊤ : Subgroup (G ⧸ B)) n := by
      rw [Subgroup.map_lowerCentralSeries,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective B)]
    intro x hx
    have h1 : QuotientGroup.mk' B x ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (G ⧸ B)) n :=
      hmap ▸ ⟨x, hx, rfl⟩
    rw [hn, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    exact h1
  have hdesc : ∀ m : ℕ, m ≤ r →
      Subgroup.lowerCentralSeries (⊤ : Subgroup G) (n + m) ≤ s.sub ⟨r - m, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      have hlast : (⟨r - 0, by omega⟩ : Fin (r + 1)) = Fin.last r := by ext; simp
      rw [Nat.add_zero, hlast, s.top_eq]
      exact hle_B
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      rw [← Nat.add_assoc, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
      intro x hx y _
      let j : Fin r := ⟨r - (m + 1), by omega⟩
      have hx' : x ∈ s.sub j.succ := by
        have hj : j.succ = ⟨r - m, by omega⟩ := by ext; simp [j]; omega
        exact hj.symm ▸ hprev hx
      exact s.central j x hx' y
  refine ⟨n + r, eq_bot_iff.mpr fun q hq ↦ ?_⟩
  have hmap : (Subgroup.lowerCentralSeries (⊤ : Subgroup G) (n + r)).map (QuotientGroup.mk' A) =
      Subgroup.lowerCentralSeries (⊤ : Subgroup (G ⧸ A)) (n + r) := by
    rw [Subgroup.map_lowerCentralSeries,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective A)]
  rw [← hmap] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  have hxA : x ∈ A := by
    have h1 := hdesc r le_rfl hx
    have h0 : (⟨r - r, by omega⟩ : Fin (r + 1)) = 0 := by ext; simp
    rw [h0, s.bot_eq] at h1
    exact h1
  rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact hxA

/-- Any group admitting a `CentralCyclicSeries` is finitely generated and nilpotent. -/
theorem fg_and_isNilpotent_of_centralCyclicSeries {G : Type*} [Group G] {r : ℕ}
    (C : CentralCyclicSeries G r) : Group.FG G ∧ Group.IsNilpotent G := by
  classical
  constructor
  · let S : Finset G := Finset.univ.image C.gen
    refine Group.fg_iff'.mpr ⟨S.card, S, rfl, eq_top_iff.mpr fun x _ ↦ ?_⟩
    have hsub : ∀ j : Fin (r + 1), C.sub j ≤ Subgroup.closure (S : Set G) := fun j ↦ by
      refine Fin.induction ?_ ?_ j
      · rw [C.bot_eq]; exact bot_le
      · intro i ih y hy
        obtain ⟨u, hu, k, rfl⟩ := C.gen_cover i y hy
        refine Subgroup.mul_mem _ (ih hu) (Subgroup.zpow_mem _ ?_ k)
        exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨i, Finset.mem_univ i, rfl⟩))
    exact hsub (Fin.last r) (C.top_eq.symm ▸ Subgroup.mem_top x)
  · rw [Subgroup.nilpotent_iff_lowerCentralSeries]
    have hdesc : ∀ m : ℕ, m ≤ r →
        Subgroup.lowerCentralSeries (⊤ : Subgroup G) m ≤ C.sub ⟨r - m, by omega⟩ := by
      intro m
      induction m with
      | zero =>
        intro _
        have hlast : (⟨r - 0, by omega⟩ : Fin (r + 1)) = Fin.last r := by ext; simp
        rw [Subgroup.lowerCentralSeries_zero, hlast, C.top_eq]
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
        intro x hx y _
        let j : Fin r := ⟨r - (m + 1), by omega⟩
        have hx' : x ∈ C.sub j.succ := by
          have hj : j.succ = ⟨r - m, by omega⟩ := by ext; simp [j]; omega
          exact hj.symm ▸ hprev hx
        exact C.central j x hx' y
    refine ⟨r, eq_bot_iff.mpr ?_⟩
    have h0 : (⟨r - r, by omega⟩ : Fin (r + 1)) = 0 := by ext; simp
    simpa [h0, C.bot_eq] using hdesc r le_rfl

end PartialSeries

section SplittingAndConjugacy

private lemma comm_hom_on_abelian_normal {E : Type*} [Group E] (W : Subgroup E) [W.Normal]
    (hWab : ∀ u ∈ W, ∀ v ∈ W, u * v = v * u) (x : E) :
    ∃ φ : W →* W, ∀ w : W, (φ w).val = ⁅x, w.val⁆ := by
  have hmem : ∀ w ∈ W, ⁅x, w⁆ ∈ W := fun w hw ↦ by
    rw [commutatorElement_def]
    exact W.mul_mem (‹W.Normal›.conj_mem w hw x) (W.inv_mem hw)
  refine ⟨{
    toFun := fun w ↦ ⟨⁅x, w.val⁆, hmem w.val w.property⟩
    map_one' := Subtype.ext (by simp)
    map_mul' := fun u v ↦ Subtype.ext (by
      change ⁅x, u.val * v.val⁆ = ⁅x, u.val⁆ * ⁅x, v.val⁆
      have hxv : x * v.val * x⁻¹ ∈ W := ‹W.Normal›.conj_mem v.val v.property x
      have hcomm : (x * v.val * x⁻¹) * u.val⁻¹ = u.val⁻¹ * (x * v.val * x⁻¹) :=
        hWab _ hxv _ (W.inv_mem u.property)
      have hc1 : v.val⁻¹ * u.val⁻¹ = u.val⁻¹ * v.val⁻¹ :=
        hWab _ (W.inv_mem v.property) _ (W.inv_mem u.property)
      simp only [commutatorElement_def]
      calc x * (u.val * v.val) * x⁻¹ * (u.val * v.val)⁻¹
          = (x * u.val * x⁻¹) * ((x * v.val * x⁻¹) * (v.val⁻¹ * u.val⁻¹)) := by group
        _ = (x * u.val * x⁻¹) * (((x * v.val * x⁻¹) * u.val⁻¹) * v.val⁻¹) := by
            rw [hc1]; group
        _ = (x * u.val * x⁻¹) * ((u.val⁻¹ * (x * v.val * x⁻¹)) * v.val⁻¹) := by rw [hcomm]
        _ = x * u.val * x⁻¹ * u.val⁻¹ * (x * v.val * x⁻¹ * v.val⁻¹) := by group) }, fun _ ↦ rfl⟩

/-- **Splitting and Conjugacy for Fixed-Point-Free Action on Finite Abelian Kernel**:
If `W ◁ E` is finite abelian, `commutator E` centralizes `W`, `E ⧸ W` is nilpotent, and some
`x : E` acts fixed-point-freely on `W` (i.e., `∀ w ∈ W, ⁅x, w⁆ = 1 → w = 1`), then:
1. `W` admits a complement `C : Subgroup E` (`C ⊔ W = ⊤ ∧ C ⊓ W = ⊥`), and
2. any two complements `C₁, C₂` of `W` in `E` are conjugate by an element of `W`. -/
theorem nilpotent_quotient_splitting_and_conjugacy {E : Type*} [Group E] (W : Subgroup E)
    [W.Normal] [Finite W] (hWab : ∀ u ∈ W, ∀ v ∈ W, u * v = v * u)
    (hcommW : ∀ g ∈ commutator E, ∀ w ∈ W, g * w = w * g)
    (hnil : Group.IsNilpotent (E ⧸ W))
    (x : E) (hfix : ∀ w ∈ W, ⁅x, w⁆ = 1 → w = 1) :
    (∃ C : Subgroup E, C ⊔ W = ⊤ ∧ C ⊓ W = ⊥) ∧
    (∀ C₁ C₂ : Subgroup E, C₁ ⊔ W = ⊤ → C₁ ⊓ W = ⊥ → C₂ ⊔ W = ⊤ → C₂ ⊓ W = ⊥ →
      ∃ w ∈ W, C₁.map (MulAut.conj w).toMonoidHom = C₂) := by
  obtain ⟨c, hc⟩ := (Subgroup.nilpotent_iff_lowerCentralSeries (G := E ⧸ W)).mp hnil
  induction c generalizing E with
  | zero =>
    rw [Subgroup.lowerCentralSeries_zero] at hc
    have hWtop : W = ⊤ := eq_top_iff.mpr fun g _ ↦ by
      have : (QuotientGroup.mk g : E ⧸ W) ∈ (⊥ : Subgroup (E ⧸ W)) := hc ▸ Subgroup.mem_top _
      rwa [Subgroup.mem_bot, QuotientGroup.eq_one_iff] at this
    have hx1 : x = 1 := hfix x (hWtop ▸ Subgroup.mem_top x) (by simp)
    have hWbot : W = ⊥ := eq_bot_iff.mpr fun w hw ↦ by
      rw [Subgroup.mem_bot]; exact hfix w hw (by simp [hx1])
    refine ⟨⟨⊥, by rw [hWtop, bot_sup_eq], by simp⟩, fun C₁ C₂ _ _ _ _ ↦ ⟨1, W.one_mem, ?_⟩⟩
    have hEsub : ∀ g : E, g = 1 := fun g ↦
      Subgroup.mem_bot.mp (hWbot ▸ hWtop ▸ Subgroup.mem_top g)
    ext g; simp [hEsub g]
  | succ c ih =>
    obtain ⟨φ, hφ⟩ := comm_hom_on_abelian_normal W hWab x
    have hφ_inj : Function.Injective φ := fun u v h ↦ by
      have h1 : φ (u * v⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
      have h2 : ⁅x, (u * v⁻¹).val⁆ = 1 := (hφ _).symm.trans (congrArg Subtype.val h1)
      have h3 : u.val * v.val⁻¹ = 1 := hfix _ (u * v⁻¹).property h2
      exact Subtype.ext (eq_of_mul_inv_eq_one h3)
    have hφ_surj : Function.Surjective φ := Finite.injective_iff_surjective.mp hφ_inj
    have hsurj : ∀ w ∈ W, ∃ u ∈ W, ⁅x, u⁆ = w := fun w hw ↦ by
      obtain ⟨u, hu⟩ := hφ_surj ⟨w, hw⟩
      exact ⟨u.val, u.property, (hφ u).symm.trans (congrArg Subtype.val hu)⟩
    cases c with
    | zero =>
      -- c + 1 = 1: commutator (E ⧸ W) = ⊥, so commutator E ≤ W!
      have hcomm_le_W : ∀ a b : E, ⁅a, b⁆ ∈ W := fun a b ↦ by
        have h1 : (QuotientGroup.mk ⁅a, b⁆ : E ⧸ W) ∈
            Subgroup.lowerCentralSeries (⊤ : Subgroup (E ⧸ W)) 1 := by
          rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
          exact Subgroup.commutator_mem_commutator
            (Subgroup.mem_top (QuotientGroup.mk a : E ⧸ W))
            (Subgroup.mem_top (QuotientGroup.mk b : E ⧸ W))
        rw [hc, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at h1
        exact h1
      let C : Subgroup E := Subgroup.centralizer {x}
      have hC_mem : ∀ g : E, g ∈ C ↔ x * g = g * x := fun g ↦ by
        simp [C, Subgroup.mem_centralizer_iff]
      have hC_inf : C ⊓ W = ⊥ := eq_bot_iff.mpr fun w ⟨hwC, hwW⟩ ↦ by
        rw [Subgroup.mem_bot]
        exact hfix w hwW (commutatorElement_eq_one_iff_mul_comm.mpr ((hC_mem w).mp hwC))
      have hC_sup : C ⊔ W = ⊤ := eq_top_iff.mpr fun g _ ↦ by
        obtain ⟨w, hwW, hxw⟩ := hsurj ⁅x, g⁆ (hcomm_le_W x g)
        have hwg : w⁻¹ * g ∈ C := by
          rw [hC_mem]
          have h1 : x * w⁻¹ * x⁻¹ = ⁅x, w⁆⁻¹ * w⁻¹ := by
            have hinv : ⁅x, w⁻¹⁆ = ⁅x, w⁆⁻¹ := by
              have h := congrArg Subtype.val (map_inv φ ⟨w, hwW⟩)
              simp only [Subgroup.coe_inv, hφ] at h
              exact h
            have hdef : ⁅x, w⁻¹⁆ * w⁻¹ = x * w⁻¹ * x⁻¹ := by simp [commutatorElement_def]
            rw [← hdef, hinv]
          have h2 : x * g * x⁻¹ = ⁅x, g⁆ * g := by simp [commutatorElement_def]
          have h3 : w⁻¹ * ⁅x, g⁆ = ⁅x, g⁆ * w⁻¹ := hWab _ (W.inv_mem hwW) _ (hcomm_le_W x g)
          have hconj : x * (w⁻¹ * g) * x⁻¹ = w⁻¹ * g := by
            calc x * (w⁻¹ * g) * x⁻¹ = (x * w⁻¹ * x⁻¹) * (x * g * x⁻¹) := by group
              _ = (⁅x, w⁆⁻¹ * w⁻¹) * (⁅x, g⁆ * g) := by rw [h1, h2]
              _ = ⁅x, w⁆⁻¹ * (w⁻¹ * ⁅x, g⁆) * g := by group
              _ = ⁅x, w⁆⁻¹ * (⁅x, g⁆ * w⁻¹) * g := by rw [h3]
              _ = (⁅x, w⁆⁻¹ * ⁅x, g⁆) * (w⁻¹ * g) := by group
              _ = w⁻¹ * g := by rw [hxw, inv_mul_cancel, one_mul]
          calc x * (w⁻¹ * g) = (x * (w⁻¹ * g) * x⁻¹) * x := by group
            _ = (w⁻¹ * g) * x := by rw [hconj]
        have hg : g = w * (w⁻¹ * g) := by group
        rw [hg]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hwW) (Subgroup.mem_sup_left hwg)
      have hconj_C : ∀ K : Subgroup E, K ⊔ W = ⊤ → K ⊓ W = ⊥ →
          ∃ w ∈ W, K.map (MulAut.conj w).toMonoidHom = C := by
        intro K hKsup hKinf
        have hx_in : x ∈ K ⊔ W := by rw [hKsup]; trivial
        obtain ⟨c₀, hc₀K, w₁, hw₁W, hx_eq⟩ := mem_sup_of_normal hx_in
        -- c₀ * w₁ = x, so x = w₀ * c₀ where w₀ = c₀ * w₁ * c₀⁻¹ ∈ W!
        let w₀ : E := c₀ * w₁ * c₀⁻¹
        have hw₀W : w₀ ∈ W := ‹W.Normal›.conj_mem w₁ hw₁W c₀
        have hx_eq' : w₀ * c₀ = x := by
          change c₀ * w₁ * c₀⁻¹ * c₀ = x
          rw [mul_assoc, mul_assoc, inv_mul_cancel, mul_one]; exact hx_eq
        obtain ⟨w, hwW, hxw⟩ := hsurj w₀⁻¹ (W.inv_mem hw₀W)
        have hwx : w * c₀ * w⁻¹ = x := by
          have hc₀_eq : c₀ = w₀⁻¹ * x := eq_inv_mul_of_mul_eq hx_eq'
          have hww₀ : w * w₀⁻¹ * w⁻¹ = w₀⁻¹ := by
            have := hWab w hwW w₀⁻¹ (W.inv_mem hw₀W); rw [this]; group
          have hwx_eq : w * x * w⁻¹ = ⁅x, w⁆⁻¹ * x := by
            simp only [commutatorElement_def, mul_inv_rev, inv_inv]; group
          calc w * c₀ * w⁻¹ = (w * w₀⁻¹ * w⁻¹) * (w * x * w⁻¹) := by rw [hc₀_eq]; group
            _ = w₀⁻¹ * (⁅x, w⁆⁻¹ * x) := by rw [hww₀, hwx_eq]
            _ = (w₀⁻¹ * ⁅x, w⁆⁻¹) * x := by group
            _ = (w₀⁻¹ * w₀) * x := by rw [hxw, inv_inv]
            _ = x := by group
        let K' := K.map (MulAut.conj w).toMonoidHom
        have hxK' : x ∈ K' := ⟨c₀, hc₀K, hwx⟩
        have hK'inf : K' ⊓ W = ⊥ := eq_bot_iff.mpr fun u ⟨⟨k, hkK, hku⟩, huW⟩ ↦ by
          have hkW : k ∈ W := by
            have : k = w⁻¹ * u * w := by rw [← hku]; change k = w⁻¹ * (w * k * w⁻¹) * w; group
            rw [this]; simpa using ‹W.Normal›.conj_mem u huW w⁻¹
          have hk1 : k = 1 := Subgroup.mem_bot.mp (hKinf ▸ ⟨hkK, hkW⟩)
          rw [Subgroup.mem_bot, ← hku, hk1, map_one]
        have hK'leC : K' ≤ C := fun y hy ↦ by
          rw [hC_mem, ← commutatorElement_eq_one_iff_mul_comm]
          have hcommK' : ⁅x, y⁆ ∈ K' :=
            K'.mul_mem (K'.mul_mem (K'.mul_mem hxK' hy) (K'.inv_mem hxK')) (K'.inv_mem hy)
          exact Subgroup.mem_bot.mp (hK'inf ▸ ⟨hcommK', hcomm_le_W x y⟩)
        have hK'sup : K' ⊔ W = ⊤ := eq_top_iff.mpr fun g _ ↦ by
          have h1 : w⁻¹ * g * w ∈ K ⊔ W := by rw [hKsup]; trivial
          obtain ⟨k, hkK, u, huW, hku⟩ := mem_sup_of_normal h1
          have hg : g = (w * k * w⁻¹) * (w * u * w⁻¹) := by
            have := congrArg (fun z ↦ w * z * w⁻¹) hku
            simpa [mul_assoc] using this.symm
          rw [hg]
          exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨k, hkK, rfl⟩)
            (Subgroup.mem_sup_right (‹W.Normal›.conj_mem u huW w))
        refine ⟨w, hwW, le_antisymm hK'leC fun z hzC ↦ ?_⟩
        have hz_in : z ∈ K' ⊔ W := by rw [hK'sup]; trivial
        obtain ⟨k, hkK', u, huW, rfl⟩ := mem_sup_of_normal hz_in
        have huC : u ∈ C := by
          have : u = k⁻¹ * (k * u) := by group
          rw [this]; exact C.mul_mem (C.inv_mem (hK'leC hkK')) hzC
        have hu1 : u = 1 := Subgroup.mem_bot.mp (hC_inf ▸ ⟨huC, huW⟩)
        rw [hu1, mul_one]; exact hkK'
      refine ⟨⟨C, hC_sup, hC_inf⟩, fun C₁ C₂ h1s h1i h2s h2i ↦ ?_⟩
      obtain ⟨w₁, hw₁W, hw₁eq⟩ := hconj_C C₁ h1s h1i
      obtain ⟨w₂, hw₂W, hw₂eq⟩ := hconj_C C₂ h2s h2i
      refine ⟨w₂⁻¹ * w₁, W.mul_mem (W.inv_mem hw₂W) hw₁W, ?_⟩
      have hcomp : (MulAut.conj (w₂⁻¹ * w₁)).toMonoidHom =
          (MulAut.conj w₂⁻¹).toMonoidHom.comp (MulAut.conj w₁).toMonoidHom := by
        ext g; simp [MulAut.conj_apply, mul_assoc]
      rw [hcomp, ← Subgroup.map_map, hw₁eq, ← hw₂eq, Subgroup.map_map]
      have hid : (MulAut.conj w₂⁻¹).toMonoidHom.comp (MulAut.conj w₂).toMonoidHom =
          MonoidHom.id E := by ext g; simp [MulAut.conj_apply]; group
      rw [hid, Subgroup.map_id]
    | succ c' =>
      -- c + 1 = c' + 2 ≥ 2: pass to E ⧸ Z₀ where Z₀ = L ⊓ C_E(x) ≤ Z(E)!
      let k₀ : ℕ := c' + 1
      let π : E →* E ⧸ W := QuotientGroup.mk' W
      let L_of : ℕ → Subgroup E :=
        fun n ↦ (Subgroup.lowerCentralSeries (⊤ : Subgroup (E ⧸ W)) n).comap π
      let L : Subgroup E := L_of k₀
      have hL_norm : L.Normal := inferInstance
      have hW_le_L : W ≤ L := fun w hw ↦ by
        change π w ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (E ⧸ W)) k₀
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff w).mpr hw]
        exact (Subgroup.lowerCentralSeries (⊤ : Subgroup (E ⧸ W)) k₀).one_mem
      have hL_comm_W : ∀ a ∈ L, ∀ g : E, ⁅a, g⁆ ∈ W := fun a ha g ↦ by
        have h1 : π ⁅a, g⁆ ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (E ⧸ W)) (k₀ + 1) := by
          rw [map_commutatorElement, Subgroup.lowerCentralSeries_succ]
          exact Subgroup.commutator_mem_commutator ha (Subgroup.mem_top _)
        rw [hc, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
        exact h1
      have hL_cent_W : ∀ a ∈ L, ∀ w ∈ W, a * w = w * a := fun a ha w hw ↦ by
        have h1 : π a ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (E ⧸ W)) 1 :=
          Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup (E ⧸ W)) (by omega : 1 ≤ k₀) ha
        have hmap1 : (commutator E).map π =
            Subgroup.lowerCentralSeries (⊤ : Subgroup (E ⧸ W)) 1 := by
          rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero]
          have htop : (⊤ : Subgroup E).map π = ⊤ :=
            Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective W)
          simpa [commutator_def, htop] using
            Subgroup.map_commutator (⊤ : Subgroup E) (⊤ : Subgroup E) π
        have h1' : π a ∈ (commutator E).map π := hmap1.symm ▸ h1
        obtain ⟨d, hd, hda⟩ := h1'
        have hw' : d⁻¹ * a ∈ W := by
          have : π (d⁻¹ * a) = 1 := by rw [map_mul, map_inv, hda, inv_mul_cancel]
          rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
        have ha_eq : a = d * (d⁻¹ * a) := by group
        rw [ha_eq, mul_assoc, hWab _ hw' w hw, ← mul_assoc, hcommW d hd w hw, mul_assoc]
      let Z₀ : Subgroup E := L ⊓ Subgroup.centralizer {x}
      have hZ₀_mem : ∀ z : E, z ∈ Z₀ ↔ z ∈ L ∧ x * z = z * x := fun z ↦ by
        simp [Z₀, Subgroup.mem_centralizer_iff]
      -- Prove Z₀ ≤ Subgroup.center E by descending induction on L_of j!
      have hZ₀_cent : ∀ z ∈ Z₀, ∀ g : E, g * z = z * g := by
        intro z hz
        have ⟨hzL, hxz⟩ := (hZ₀_mem z).mp hz
        -- Key Hall–Witt identity: ⁅x, ⁅g, z⁆⁆ = ⁅⁅x, g⁆, z⁆ for any g : E!
        have hkey : ∀ g : E, ⁅x, ⁅g, z⁆⁆ = ⁅⁅x, g⁆, z⁆ := fun g ↦ by
          have hwW : ⁅g, z⁆ ∈ W := by
            have hrel : ⁅g, z⁆ = ⁅z, g⁆⁻¹ := by simp [commutatorElement_def, mul_assoc]
            rw [hrel]; exact W.inv_mem (hL_comm_W z hzL g)
          have hd : ⁅x, g⁆ ∈ commutator E :=
            Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top g)
          have hdw : ⁅x, g⁆ * ⁅g, z⁆ * ⁅x, g⁆⁻¹ = ⁅g, z⁆ := by
            rw [hcommW _ hd _ hwW]; group
          have hconj : x * (g * z * g⁻¹) * x⁻¹ = (x * ⁅g, z⁆ * x⁻¹) * z := by
            have hgz : g * z * g⁻¹ = ⁅g, z⁆ * z := by simp [commutatorElement_def]
            have h1 : x * (g * z * g⁻¹) * x⁻¹ = (x * ⁅g, z⁆ * x⁻¹) * (x * z * x⁻¹) := by
              rw [hgz]; group
            rw [h1, hxz]; group
          have hconj2 : x * (g * z * g⁻¹) * x⁻¹ = ⁅g, z⁆ * (⁅x, g⁆ * z * ⁅x, g⁆⁻¹) := by
            have hxg : x * g * x⁻¹ = ⁅x, g⁆ * g := by simp [commutatorElement_def]
            have hgz : g * z * g⁻¹ = ⁅g, z⁆ * z := by simp [commutatorElement_def]
            calc x * (g * z * g⁻¹) * x⁻¹
                = (x * g * x⁻¹) * (x * z * x⁻¹) * (x * g * x⁻¹)⁻¹ := by group
              _ = (⁅x, g⁆ * g) * z * (⁅x, g⁆ * g)⁻¹ := by
                  rw [hxg, show x * z * x⁻¹ = z by rw [hxz]; group]
              _ = ⁅x, g⁆ * (g * z * g⁻¹) * ⁅x, g⁆⁻¹ := by group
              _ = ⁅x, g⁆ * (⁅g, z⁆ * z) * ⁅x, g⁆⁻¹ := by rw [hgz]
              _ = (⁅x, g⁆ * ⁅g, z⁆ * ⁅x, g⁆⁻¹) * (⁅x, g⁆ * z * ⁅x, g⁆⁻¹) := by group
              _ = ⁅g, z⁆ * (⁅x, g⁆ * z * ⁅x, g⁆⁻¹) := by rw [hdw]
          have heq : ⁅g, z⁆ * (⁅x, g⁆ * z * ⁅x, g⁆⁻¹) = (x * ⁅g, z⁆ * x⁻¹) * z :=
            hconj2.symm.trans hconj
          have hxW : x * ⁅g, z⁆ * x⁻¹ ∈ W := ‹W.Normal›.conj_mem _ hwW x
          have hcomm_w : ⁅g, z⁆⁻¹ * (x * ⁅g, z⁆ * x⁻¹) = (x * ⁅g, z⁆ * x⁻¹) * ⁅g, z⁆⁻¹ :=
            hWab _ (W.inv_mem hwW) _ hxW
          calc ⁅x, ⁅g, z⁆⁆ = (x * ⁅g, z⁆ * x⁻¹) * ⁅g, z⁆⁻¹ := by simp [commutatorElement_def]
            _ = ⁅g, z⁆⁻¹ * (x * ⁅g, z⁆ * x⁻¹) := hcomm_w.symm
            _ = ⁅g, z⁆⁻¹ * ((x * ⁅g, z⁆ * x⁻¹) * z) * z⁻¹ := by group
            _ = ⁅g, z⁆⁻¹ * (⁅g, z⁆ * (⁅x, g⁆ * z * ⁅x, g⁆⁻¹)) * z⁻¹ := by rw [← heq]
            _ = ⁅⁅x, g⁆, z⁆ := by simp [commutatorElement_def, mul_assoc]
        have hdesc : ∀ m : ℕ, m ≤ k₀ + 1 → ∀ g ∈ L_of (k₀ + 1 - m), ⁅g, z⁆ = 1 := by
          intro m
          induction m with
          | zero =>
            intro _ g hg
            have hgW : g ∈ W := by
              change π g ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (E ⧸ W)) (k₀ + 1) at hg
              rw [hc, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hg
              exact hg
            exact commutatorElement_eq_one_iff_mul_comm.mpr (hL_cent_W z hzL g hgW).symm
          | succ m ihm =>
            intro hm g hg
            have hxg_mem : ⁅x, g⁆ ∈ L_of (k₀ + 1 - m) := by
              have hidx : k₀ + 1 - m = (k₀ + 1 - (m + 1)) + 1 := by omega
              rw [hidx]
              change π ⁅x, g⁆ ∈
                Subgroup.lowerCentralSeries (⊤ : Subgroup (E ⧸ W)) ((k₀ + 1 - (m + 1)) + 1)
              rw [map_commutatorElement]
              have hcomm1 : ⁅π g, π x⁆ ∈
                  Subgroup.lowerCentralSeries (⊤ : Subgroup (E ⧸ W)) ((k₀ + 1 - (m + 1)) + 1) := by
                rw [Subgroup.lowerCentralSeries_succ]
                exact Subgroup.commutator_mem_commutator hg (Subgroup.mem_top _)
              have hinv : ⁅π x, π g⁆ = ⁅π g, π x⁆⁻¹ := by simp [commutatorElement_def, mul_assoc]
              rw [hinv]
              exact (Subgroup.lowerCentralSeries (⊤ : Subgroup (E ⧸ W)) _).inv_mem hcomm1
            have h1 : ⁅x, ⁅g, z⁆⁆ = 1 := (hkey g).trans (ihm (by omega) _ hxg_mem)
            have hwW : ⁅g, z⁆ ∈ W := by
              have hrel : ⁅g, z⁆ = ⁅z, g⁆⁻¹ := by simp [commutatorElement_def, mul_assoc]
              rw [hrel]; exact W.inv_mem (hL_comm_W z hzL g)
            exact hfix _ hwW h1
        intro g
        have h0 : ⁅g, z⁆ = 1 := hdesc (k₀ + 1) le_rfl g (by
          rw [Nat.sub_self]
          change π g ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (E ⧸ W)) 0
          rw [Subgroup.lowerCentralSeries_zero]; trivial)
        exact commutatorElement_eq_one_iff_mul_comm.mp h0
      have hZ₀_norm : Z₀.Normal :=
        ⟨fun z hz g ↦ by rw [hZ₀_cent z hz g]; simpa using hz⟩
      have hZ₀_inf_W : Z₀ ⊓ W = ⊥ := eq_bot_iff.mpr fun w ⟨hwZ, hwW⟩ ↦ by
        rw [Subgroup.mem_bot]
        exact hfix w hwW (commutatorElement_eq_one_iff_mul_comm.mpr ((hZ₀_mem w).mp hwZ).2)
      have hZ₀_sup_W : Z₀ ⊔ W = L := le_antisymm (sup_le inf_le_left hW_le_L) fun a haL ↦ by
        have hxaW : ⁅x, a⁆ ∈ W := by
          have hrel : ⁅x, a⁆ = ⁅a, x⁆⁻¹ := by simp [commutatorElement_def, mul_assoc]
          rw [hrel]; exact W.inv_mem (hL_comm_W a haL x)
        obtain ⟨w, hwW, hxw⟩ := hsurj ⁅x, a⁆ hxaW
        have hwa : w⁻¹ * a ∈ Z₀ := by
          rw [hZ₀_mem]
          refine ⟨L.mul_mem (L.inv_mem (hW_le_L hwW)) haL, ?_⟩
          have h1 : x * w⁻¹ * x⁻¹ = ⁅x, w⁆⁻¹ * w⁻¹ := by
            have hinv : ⁅x, w⁻¹⁆ = ⁅x, w⁆⁻¹ := by
              have h := congrArg Subtype.val (map_inv φ ⟨w, hwW⟩)
              simp only [Subgroup.coe_inv, hφ] at h
              exact h
            have hdef : ⁅x, w⁻¹⁆ * w⁻¹ = x * w⁻¹ * x⁻¹ := by simp [commutatorElement_def]
            rw [← hdef, hinv]
          have h2 : x * a * x⁻¹ = ⁅x, a⁆ * a := by simp [commutatorElement_def]
          have h3 : w⁻¹ * ⁅x, a⁆ = ⁅x, a⁆ * w⁻¹ := hWab _ (W.inv_mem hwW) _ hxaW
          have hconj : x * (w⁻¹ * a) * x⁻¹ = w⁻¹ * a := by
            calc x * (w⁻¹ * a) * x⁻¹ = (x * w⁻¹ * x⁻¹) * (x * a * x⁻¹) := by group
              _ = (⁅x, w⁆⁻¹ * w⁻¹) * (⁅x, a⁆ * a) := by rw [h1, h2]
              _ = ⁅x, w⁆⁻¹ * (w⁻¹ * ⁅x, a⁆) * a := by group
              _ = ⁅x, w⁆⁻¹ * (⁅x, a⁆ * w⁻¹) * a := by rw [h3]
              _ = (⁅x, w⁆⁻¹ * ⁅x, a⁆) * (w⁻¹ * a) := by group
              _ = w⁻¹ * a := by rw [hxw, inv_mul_cancel, one_mul]
          calc x * (w⁻¹ * a) = (x * (w⁻¹ * a) * x⁻¹) * x := by group
            _ = (w⁻¹ * a) * x := by rw [hconj]
        have ha_eq : a = (w⁻¹ * a) * w := by
          rw [mul_assoc, hL_cent_W a haL w hwW]; group
        rw [ha_eq]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hwa) (Subgroup.mem_sup_right hwW)
      -- Every complement K of W in E MUST contain Z₀!
      have hZ₀_le_comp : ∀ K : Subgroup E, K ⊔ W = ⊤ → K ⊓ W = ⊥ → Z₀ ≤ K := by
        intro K hKsup hKinf z hzZ
        have hz_in : z ∈ K ⊔ W := by rw [hKsup]; trivial
        obtain ⟨c, hcK, w, hwW, hcw⟩ := mem_sup_of_normal hz_in
        have hx_in : x ∈ K ⊔ W := by rw [hKsup]; trivial
        obtain ⟨c₀, hc₀K, w₀, hw₀W, hc₀w₀⟩ := mem_sup_of_normal hx_in
        have hcL : c ∈ L := by
          have : c = z * w⁻¹ := by rw [← hcw]; group
          rw [this]; exact L.mul_mem ((hZ₀_mem z).mp hzZ).1 (L.inv_mem (hW_le_L hwW))
        have hcomm_1 : ⁅c₀, c⁆ = 1 := by
          have h1 : ⁅c₀, c⁆ ∈ K :=
            K.mul_mem (K.mul_mem (K.mul_mem hc₀K hcK) (K.inv_mem hc₀K)) (K.inv_mem hcK)
          have h2 : ⁅c₀, c⁆ ∈ W := by
            have hrel : ⁅c₀, c⁆ = ⁅c, c₀⁆⁻¹ := by simp [commutatorElement_def, mul_assoc]
            rw [hrel]; exact W.inv_mem (hL_comm_W c hcL c₀)
          exact Subgroup.mem_bot.mp (hKinf ▸ ⟨h1, h2⟩)
        have hc₀c : c₀ * c * c₀⁻¹ = c := by
          rw [commutatorElement_eq_one_iff_mul_comm] at hcomm_1; rw [hcomm_1]; group
        have hconj_c : c₀ * c * c₀⁻¹ = z * (x * w⁻¹ * x⁻¹) := by
          have hc_eq : c = z * w⁻¹ := by rw [← hcw]; group
          have hc₀_eq : c₀ = x * w₀⁻¹ := by rw [← hc₀w₀]; group
          have hw₀c : w₀⁻¹ * c * w₀ = c := by
            rw [← hL_cent_W c hcL w₀⁻¹ (W.inv_mem hw₀W)]; group
          have hxz : x * z * x⁻¹ = z := by rw [((hZ₀_mem z).mp hzZ).2]; group
          calc c₀ * c * c₀⁻¹ = x * (w₀⁻¹ * c * w₀) * x⁻¹ := by rw [hc₀_eq]; group
            _ = x * (z * w⁻¹) * x⁻¹ := by rw [hw₀c, hc_eq]
            _ = (x * z * x⁻¹) * (x * w⁻¹ * x⁻¹) := by group
            _ = z * (x * w⁻¹ * x⁻¹) := by rw [hxz]
        have hxw_inv : x * w⁻¹ * x⁻¹ = w⁻¹ := by
          have h1 : z * (x * w⁻¹ * x⁻¹) = z * w⁻¹ := hconj_c.symm.trans (hc₀c.trans (by
            rw [← hcw]; group))
          exact mul_left_cancel h1
        have hw_inv_1 : w⁻¹ = 1 := hfix w⁻¹ (W.inv_mem hwW) (by
          rw [commutatorElement_def, hxw_inv, mul_inv_cancel])
        have hw1 : w = 1 := inv_eq_one.mp hw_inv_1
        rw [← hcw, hw1, mul_one]; exact hcK
      -- Pass to E' := E ⧸ Z₀!
      let q : E →* E ⧸ Z₀ := QuotientGroup.mk' Z₀
      let W' : Subgroup (E ⧸ Z₀) := W.map q
      have hW'_norm : W'.Normal := ‹W.Normal›.map q (QuotientGroup.mk'_surjective Z₀)
      have hW'_fin : Finite W' :=
        Finite.of_surjective (q.subgroupMap W) (q.subgroupMap_surjective W)
      have hW'_ab : ∀ u ∈ W', ∀ v ∈ W', u * v = v * u := by
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        rw [← map_mul, ← map_mul, hWab u hu v hv]
      have hW'_comm : ∀ g ∈ commutator (E ⧸ Z₀), ∀ w ∈ W', g * w = w * g := by
        have hmapC : (commutator E).map q = commutator (E ⧸ Z₀) := by
          have htop : (⊤ : Subgroup E).map q = ⊤ :=
            Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective Z₀)
          simpa [commutator_def, htop] using
            Subgroup.map_commutator (⊤ : Subgroup E) (⊤ : Subgroup E) q
        intro g hg w hw
        rw [← hmapC] at hg
        obtain ⟨d, hd, rfl⟩ := hg
        obtain ⟨u, hu, rfl⟩ := hw
        rw [← map_mul, ← map_mul, hcommW d hd u hu]
      have hW'_fix : ∀ w ∈ W', ⁅q x, w⁆ = 1 → w = 1 := by
        rintro _ ⟨u, hu, rfl⟩ h1
        rw [← map_commutatorElement] at h1
        have h2 : ⁅x, u⁆ ∈ Z₀ := (QuotientGroup.eq_one_iff _).mp h1
        have h3 : ⁅x, u⁆ ∈ W := by
          rw [commutatorElement_def]; exact W.mul_mem (‹W.Normal›.conj_mem u hu x) (W.inv_mem hu)
        have h4 : ⁅x, u⁆ = 1 := Subgroup.mem_bot.mp (hZ₀_inf_W ▸ ⟨h2, h3⟩)
        rw [hfix u hu h4, map_one]
      -- Show lowerCentralSeries ((E ⧸ Z₀) ⧸ W') k₀ = ⊥!
      have hnil'_c : Subgroup.lowerCentralSeries (⊤ : Subgroup ((E ⧸ Z₀) ⧸ W')) k₀ = ⊥ := by
        rw [eq_bot_iff]
        intro t ht
        let ψ : E →* (E ⧸ Z₀) ⧸ W' := (QuotientGroup.mk' W').comp q
        have hψ_surj : Function.Surjective ψ :=
          (QuotientGroup.mk'_surjective W').comp (QuotientGroup.mk'_surjective Z₀)
        have hmap_lcs : (Subgroup.lowerCentralSeries (⊤ : Subgroup E) k₀).map ψ =
            Subgroup.lowerCentralSeries (⊤ : Subgroup ((E ⧸ Z₀) ⧸ W')) k₀ := by
          rw [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective ψ hψ_surj]
        rw [← hmap_lcs] at ht
        obtain ⟨g, hg, rfl⟩ := ht
        have hgL : g ∈ L := by
          have hmap_π : (Subgroup.lowerCentralSeries (⊤ : Subgroup E) k₀).map π =
              Subgroup.lowerCentralSeries (⊤ : Subgroup (E ⧸ W)) k₀ := by
            rw [Subgroup.map_lowerCentralSeries,
              Subgroup.map_top_of_surjective π (QuotientGroup.mk'_surjective W)]
          change π g ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (E ⧸ W)) k₀
          rw [← hmap_π]; exact ⟨g, hg, rfl⟩
        rw [← hZ₀_sup_W] at hgL
        obtain ⟨z, hzZ, w, hwW, rfl⟩ := mem_sup_of_normal hgL
        rw [Subgroup.mem_bot]
        change QuotientGroup.mk' W' (q (z * w)) = 1
        have hqz : q z = 1 := (QuotientGroup.eq_one_iff z).mpr hzZ
        rw [map_mul, hqz, one_mul, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact ⟨w, hwW, rfl⟩
      have hnil' : Group.IsNilpotent ((E ⧸ Z₀) ⧸ W') :=
        Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨k₀, hnil'_c⟩
      obtain ⟨⟨C', hC'sup, hC'inf⟩, hconj'⟩ :=
        ih W' hW'_ab hW'_comm hnil' (q x) hW'_fix hnil'_c
      constructor
      · refine ⟨C'.comap q, ?_, ?_⟩
        · refine eq_top_iff.mpr fun g _ ↦ ?_
          have h1 : q g ∈ C' ⊔ W' := by rw [hC'sup]; trivial
          obtain ⟨c', hc', _, ⟨w, hwW, rfl⟩, hcw⟩ := mem_sup_of_normal h1
          have hgw : g * w⁻¹ ∈ C'.comap q := by
            change q (g * w⁻¹) ∈ C'
            rw [map_mul, map_inv, ← hcw, mul_inv_cancel_right]
            exact hc'
          have hg : g = (g * w⁻¹) * w := by group
          rw [hg]
          exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hgw) (Subgroup.mem_sup_right hwW)
        · refine eq_bot_iff.mpr fun w ⟨hwC, hwW⟩ ↦ ?_
          have hqw : q w = 1 := Subgroup.mem_bot.mp (hC'inf ▸ ⟨hwC, ⟨w, hwW, rfl⟩⟩)
          have hwZ : w ∈ Z₀ := (QuotientGroup.eq_one_iff w).mp hqw
          exact hZ₀_inf_W ▸ ⟨hwZ, hwW⟩
      · intro C₁ C₂ h1s h1i h2s h2i
        have hZ1 : Z₀ ≤ C₁ := hZ₀_le_comp C₁ h1s h1i
        have hZ2 : Z₀ ≤ C₂ := hZ₀_le_comp C₂ h2s h2i
        have hmap_sup : ∀ K : Subgroup E, K ⊔ W = ⊤ → K.map q ⊔ W' = ⊤ := fun K hKs ↦ by
          rw [← Subgroup.map_sup, hKs]
          exact Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective Z₀)
        have hmap_inf : ∀ K : Subgroup E, Z₀ ≤ K → K ⊓ W = ⊥ → K.map q ⊓ W' = ⊥ :=
          fun K hZK hKi ↦ eq_bot_iff.mpr fun y ⟨⟨k, hkK, hky⟩, ⟨w, hwW, hwy⟩⟩ ↦ by
            have hkw : k⁻¹ * w ∈ Z₀ := QuotientGroup.eq.mp (hky.trans hwy.symm)
            have hwK : w ∈ K := by
              have : w = k * (k⁻¹ * w) := by group
              rw [this]; exact K.mul_mem hkK (hZK hkw)
            have hw1 : w = 1 := Subgroup.mem_bot.mp (hKi ▸ ⟨hwK, hwW⟩)
            rw [Subgroup.mem_bot, ← hwy, hw1, map_one]
        obtain ⟨_, ⟨w, hwW, rfl⟩, hconj_q⟩ := hconj' (C₁.map q) (C₂.map q)
          (hmap_sup C₁ h1s) (hmap_inf C₁ hZ1 h1i) (hmap_sup C₂ h2s) (hmap_inf C₂ hZ2 h2i)
        refine ⟨w, hwW, ?_⟩
        ext g
        constructor
        · rintro ⟨a, ha₁, rfl⟩
          have h1 : q (w * a * w⁻¹) ∈ C₂.map q := by
            rw [← hconj_q]
            exact ⟨q a, ⟨a, ha₁, rfl⟩, by simp [MulAut.conj_apply]⟩
          obtain ⟨b, hb₂, hbq⟩ := h1
          have hdiff : b⁻¹ * (w * a * w⁻¹) ∈ Z₀ := QuotientGroup.eq.mp hbq
          have heq : w * a * w⁻¹ = b * (b⁻¹ * (w * a * w⁻¹)) := by group
          change w * a * w⁻¹ ∈ C₂
          rw [heq]; exact C₂.mul_mem hb₂ (hZ2 hdiff)
        · intro hg₂
          have h1 : q g ∈ (C₁.map q).map (MulAut.conj (q w)).toMonoidHom := by
            rw [hconj_q]; exact ⟨g, hg₂, rfl⟩
          obtain ⟨_, ⟨a, ha₁, rfl⟩, hga⟩ := h1
          have hdiff : (w * a * w⁻¹)⁻¹ * g ∈ Z₀ := by
            have hq_eq : q (w * a * w⁻¹) = q g := by
              simpa [MulAut.conj_apply, map_mul, map_inv] using hga
            exact QuotientGroup.eq.mp hq_eq
          have ha' : a * ((w * a * w⁻¹)⁻¹ * g) ∈ C₁ := C₁.mul_mem ha₁ (hZ1 hdiff)
          refine ⟨a * ((w * a * w⁻¹)⁻¹ * g), ha', ?_⟩
          have hcent := hZ₀_cent _ hdiff w
          change w * (a * ((w * a * w⁻¹)⁻¹ * g)) * w⁻¹ = g
          calc w * (a * ((w * a * w⁻¹)⁻¹ * g)) * w⁻¹
              = (w * a * w⁻¹) * (w * ((w * a * w⁻¹)⁻¹ * g) * w⁻¹) := by group
            _ = (w * a * w⁻¹) * ((w * a * w⁻¹)⁻¹ * g) := by rw [hcent]; group
            _ = g := by group

/-- **Multi-Step Filtered Splitting, Conjugacy, and Self-Normalization**:
Given a group `E` with a normal filtration `⊥ = M 0 ≤ M 1 ≤ ⋯ ≤ M k` of finite subgroups such that
each quotient `M (m+1) / M m` is abelian, centralized by `commutator E` and by `M k`, `E ⧸ M k` is
nilpotent, and for each `m : Fin k` some `x m : E` acts fixed-point-freely on `M (m+1) / M m`:
1. `M k` has a complement `C ≤ E` (`C ⊔ M k = ⊤ ∧ C ⊓ M k = ⊥`),
2. any two complements `C₁, C₂` of `M k` in `E` are conjugate by an element of `M k`, and
3. every complement `C` of `M k` in `E` is self-normalizing (`Subgroup.normalizer (C : Set E) = C`).
-/
theorem multi_step_splitting_and_conjugacy {E : Type*} [Group E] {k : ℕ}
    (M : Fin (k + 1) → Subgroup E)
    (hM0 : M 0 = ⊥)
    (hMmono : ∀ m : Fin k, M m.castSucc ≤ M m.succ)
    (hMnorm : ∀ m : Fin (k + 1), (M m).Normal)
    (hMfin : Finite (M (Fin.last k)))
    (hMab : ∀ m : Fin k, ∀ u ∈ M m.succ, ∀ v ∈ M m.succ, ⁅u, v⁆ ∈ M m.castSucc)
    (hcommM : ∀ m : Fin k, ∀ g ∈ commutator E, ∀ u ∈ M m.succ, ⁅g, u⁆ ∈ M m.castSucc)
    (hMk_cent : ∀ m : Fin k, ∀ u ∈ M (Fin.last k), ∀ v ∈ M m.succ, ⁅u, v⁆ ∈ M m.castSucc)
    (hnil : Group.IsNilpotent (E ⧸ M (Fin.last k)))
    (x : Fin k → E)
    (hfix : ∀ m : Fin k, ∀ u ∈ M m.succ, ⁅x m, u⁆ ∈ M m.castSucc → u ∈ M m.castSucc) :
    (∃ C : Subgroup E, C ⊔ M (Fin.last k) = ⊤ ∧ C ⊓ M (Fin.last k) = ⊥) ∧
    (∀ C₁ C₂ : Subgroup E, C₁ ⊔ M (Fin.last k) = ⊤ → C₁ ⊓ M (Fin.last k) = ⊥ →
      C₂ ⊔ M (Fin.last k) = ⊤ → C₂ ⊓ M (Fin.last k) = ⊥ →
      ∃ u ∈ M (Fin.last k), C₁.map (MulAut.conj u).toMonoidHom = C₂) ∧
    (∀ C : Subgroup E, C ⊔ M (Fin.last k) = ⊤ → C ⊓ M (Fin.last k) = ⊥ →
      Subgroup.normalizer (C : Set E) = C) := by
  have hMlast_n : (M (Fin.last k)).Normal := hMnorm (Fin.last k)
  -- Helper: single step splitting & conjugacy at level m inside a subgroup H with M m.succ ≤ H
  -- and H ⊔ M (Fin.last k) = ⊤!
  have hstep_single : ∀ (m : Fin k) (H : Subgroup E), M m.succ ≤ H → H ⊔ M (Fin.last k) = ⊤ →
      Group.IsNilpotent (H ⧸ (M m.succ).subgroupOf H) →
      (∃ C : Subgroup H, C ⊔ (M m.succ).subgroupOf H = ⊤ ∧
        C ⊓ (M m.succ).subgroupOf H = (M m.castSucc).subgroupOf H) ∧
      (∀ C₁ C₂ : Subgroup H,
        C₁ ⊔ (M m.succ).subgroupOf H = ⊤ →
        C₁ ⊓ (M m.succ).subgroupOf H = (M m.castSucc).subgroupOf H →
        C₂ ⊔ (M m.succ).subgroupOf H = ⊤ →
        C₂ ⊓ (M m.succ).subgroupOf H = (M m.castSucc).subgroupOf H →
        ∃ u ∈ M m.succ, (C₁.map H.subtype).map (MulAut.conj u).toMonoidHom = C₂.map H.subtype) := by
    intro m H hMle hHsup hHnil
    have hMn0 : (M m.castSucc).Normal := hMnorm m.castSucc
    have hMn1 : (M m.succ).Normal := hMnorm m.succ
    let N₀ : Subgroup H := (M m.castSucc).subgroupOf H
    let N₁ : Subgroup H := (M m.succ).subgroupOf H
    have hN₀n : N₀.Normal := Subgroup.normal_subgroupOf
    have hN₁n : N₁.Normal := Subgroup.normal_subgroupOf
    have hN₀leN₁ : N₀ ≤ N₁ := fun a ha ↦ hMmono m ha
    let q : H →* H ⧸ N₀ := QuotientGroup.mk' N₀
    let W : Subgroup (H ⧸ N₀) := N₁.map q
    have hWn : W.Normal := hN₁n.map q (QuotientGroup.mk'_surjective N₀)
    have hMle_last : M m.succ ≤ M (Fin.last k) := by
      have hmon : ∀ a b : Fin (k + 1), a ≤ b → M a ≤ M b := by
        intro a b hab
        obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
        induction n generalizing b with
        | zero => have : a = b := Fin.ext (by omega); rw [this]
        | succ n ihn =>
          let b' : Fin k := ⟨a.val + n, by omega⟩
          have hb' : b'.succ = b := Fin.ext (by simp [b']; omega)
          exact (ihn b'.castSucc (Fin.le_def.mpr (by simp [b'])) (by simp [b'])).trans
            (hb' ▸ hMmono b')
      exact hmon m.succ (Fin.last k) (Fin.le_last _)
    have hN₁fin : Finite N₁ := by
      let ι : N₁ → M (Fin.last k) := fun a ↦ ⟨a.val.val, hMle_last a.property⟩
      exact Finite.of_injective ι fun a b h ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : M (Fin.last k) ↦ z.val) h))
    have hWfin : Finite W := Finite.of_surjective (q.subgroupMap N₁) (q.subgroupMap_surjective N₁)
    have hWab : ∀ u ∈ W, ∀ v ∈ W, u * v = v * u := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hMab m a.val ha b.val hb
    have hWcomm : ∀ g ∈ commutator (H ⧸ N₀), ∀ w ∈ W, g * w = w * g := by
      have hmapC : (commutator H).map q = commutator (H ⧸ N₀) := by
        have htop : (⊤ : Subgroup H).map q = ⊤ :=
          Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective N₀)
        simpa [commutator_def, htop] using
          Subgroup.map_commutator (⊤ : Subgroup H) (⊤ : Subgroup H) q
      intro g hg w hw
      rw [← hmapC] at hg
      obtain ⟨d, hd, rfl⟩ := hg
      obtain ⟨a, ha, rfl⟩ := hw
      have hdE : d.val ∈ commutator E := by
        have hle : commutator H ≤ (commutator E).comap H.subtype := by
          rw [commutator_eq_closure, Subgroup.closure_le]
          rintro _ ⟨u, v, rfl⟩
          exact Subgroup.commutator_mem_commutator
            (Subgroup.mem_top u.val) (Subgroup.mem_top v.val)
        exact hle hd
      rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hcommM m d.val hdE a.val ha
    -- Write x m = h_x * u_x with h_x ∈ H, u_x ∈ M (Fin.last k)!
    have hx_in : x m ∈ H ⊔ M (Fin.last k) := by rw [hHsup]; trivial
    obtain ⟨hx, hhxH, ux, huxM, hxeq⟩ := mem_sup_of_normal hx_in
    let xH : H := ⟨hx, hhxH⟩
    have hWfix : ∀ w ∈ W, ⁅q xH, w⁆ = 1 → w = 1 := by
      rintro _ ⟨a, ha, rfl⟩ h1
      rw [← map_commutatorElement, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
      have hxa : ⁅hx, a.val⁆ ∈ M m.castSucc := h1
      have huxa : ⁅ux, a.val⁆ ∈ M m.castSucc := hMk_cent m ux huxM a.val ha
      have hxm_a : ⁅x m, a.val⁆ ∈ M m.castSucc := by
        have hrel : ⁅hx * ux, a.val⁆ = (hx * ⁅ux, a.val⁆ * hx⁻¹) * ⁅hx, a.val⁆ := by
          simp only [commutatorElement_def]; group
        rw [← hxeq, hrel]
        exact (M m.castSucc).mul_mem (hMn0.conj_mem _ huxa hx) hxa
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hfix m a.val ha hxm_a
    have hQnil : Group.IsNilpotent ((H ⧸ N₀) ⧸ W) := by
      let ψ : H ⧸ N₁ →* (H ⧸ N₀) ⧸ W :=
        QuotientGroup.lift N₁ ((QuotientGroup.mk' W).comp q) fun a ha ↦ by
          change QuotientGroup.mk' W (q a) = 1
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact ⟨a, ha, rfl⟩
      have hψ_surj : Function.Surjective ψ := fun t ↦ by
        obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective t
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
        exact ⟨QuotientGroup.mk a, rfl⟩
      exact Group.nilpotent_of_surjective ψ hψ_surj
    obtain ⟨⟨C', hC'sup, hC'inf⟩, hconj'⟩ :=
      nilpotent_quotient_splitting_and_conjugacy W hWab hWcomm hQnil (q xH) hWfix
    constructor
    · refine ⟨C'.comap q, ?_, ?_⟩
      · refine eq_top_iff.mpr fun a _ ↦ ?_
        have h1 : q a ∈ C' ⊔ W := by rw [hC'sup]; trivial
        obtain ⟨c', hc', _, ⟨u, hu, rfl⟩, hcu⟩ := mem_sup_of_normal h1
        have hau : a * u⁻¹ ∈ C'.comap q := by
          change q (a * u⁻¹) ∈ C'; rw [map_mul, map_inv, ← hcu, mul_inv_cancel_right]; exact hc'
        have ha_eq : a = (a * u⁻¹) * u := by group
        rw [ha_eq]; exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hau) (Subgroup.mem_sup_right hu)
      · refine le_antisymm ?_ (le_inf (fun a ha ↦ by
          change q a ∈ C'
          rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff a).mpr ha]; exact C'.one_mem)
          hN₀leN₁)
        intro a ⟨haC, haN₁⟩
        have hqa : q a = 1 := Subgroup.mem_bot.mp (hC'inf ▸ ⟨haC, ⟨a, haN₁, rfl⟩⟩)
        exact (QuotientGroup.eq_one_iff a).mp hqa
    · intro C₁ C₂ h1s h1i h2s h2i
      have hN₀1 : N₀ ≤ C₁ := by
        change (M m.castSucc).subgroupOf H ≤ C₁; rw [← h1i]; exact inf_le_left
      have hN₀2 : N₀ ≤ C₂ := by
        change (M m.castSucc).subgroupOf H ≤ C₂; rw [← h2i]; exact inf_le_left
      have hms : ∀ K : Subgroup H, K ⊔ N₁ = ⊤ → K.map q ⊔ W = ⊤ := fun K hKs ↦ by
        rw [← Subgroup.map_sup, hKs]
        exact Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective N₀)
      have hmi : ∀ K : Subgroup H, N₀ ≤ K → K ⊓ N₁ = N₀ → K.map q ⊓ W = ⊥ :=
        fun K hNK hKi ↦ eq_bot_iff.mpr fun y ⟨⟨a, haK, hay⟩, ⟨u, huN₁, huy⟩⟩ ↦ by
          have hau : a⁻¹ * u ∈ N₀ := QuotientGroup.eq.mp (hay.trans huy.symm)
          have huK : u ∈ K := by
            have : u = a * (a⁻¹ * u) := by group
            rw [this]; exact K.mul_mem haK (hNK hau)
          have huN₀ : u ∈ N₀ := hKi ▸ ⟨huK, huN₁⟩
          rw [Subgroup.mem_bot, ← huy, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact huN₀
      obtain ⟨_, ⟨u, huN₁, rfl⟩, hconj_q⟩ := hconj' (C₁.map q) (C₂.map q)
        (hms C₁ h1s) (hmi C₁ hN₀1 h1i) (hms C₂ h2s) (hmi C₂ hN₀2 h2i)
      refine ⟨u.val, huN₁, ?_⟩
      ext g
      constructor
      · rintro ⟨_, ⟨a, ha₁, rfl⟩, rfl⟩
        have h1 : q (u * a * u⁻¹) ∈ C₂.map q := by
          rw [← hconj_q]
          exact ⟨q a, ⟨a, ha₁, rfl⟩, by simp [MulAut.conj_apply]⟩
        obtain ⟨b, hb₂, hbq⟩ := h1
        have hdiff : b⁻¹ * (u * a * u⁻¹) ∈ N₀ := QuotientGroup.eq.mp hbq
        have hmem : u * a * u⁻¹ ∈ C₂ := by
          have : u * a * u⁻¹ = b * (b⁻¹ * (u * a * u⁻¹)) := by group
          rw [this]; exact C₂.mul_mem hb₂ (hN₀2 hdiff)
        exact ⟨u * a * u⁻¹, hmem, rfl⟩
      · rintro ⟨b, hb₂, rfl⟩
        have h1 : q b ∈ (C₁.map q).map (MulAut.conj (q u)).toMonoidHom := by
          rw [hconj_q]; exact ⟨b, hb₂, rfl⟩
        obtain ⟨_, ⟨a, ha₁, rfl⟩, hba⟩ := h1
        have hdiff : (u * a * u⁻¹)⁻¹ * b ∈ N₀ := by
          have hq_eq : q (u * a * u⁻¹) = q b := by
            simpa [MulAut.conj_apply, map_mul, map_inv] using hba
          exact QuotientGroup.eq.mp hq_eq
        have ha' : a * (u⁻¹ * ((u * a * u⁻¹)⁻¹ * b) * u) ∈ C₁ :=
          C₁.mul_mem ha₁ (hN₀1 (by simpa using hN₀n.conj_mem _ hdiff u⁻¹))
        refine ⟨(a * (u⁻¹ * ((u * a * u⁻¹)⁻¹ * b) * u)).val, ⟨_, ha', rfl⟩, ?_⟩
        change u.val * (a.val * (u.val⁻¹ * ((u.val * a.val * u.val⁻¹)⁻¹ * b.val) * u.val)) *
            u.val⁻¹ = b.val
        group
  -- Descending induction on m = k, ..., 0 for existence!
  have hex_desc : ∀ n : ℕ, n ≤ k →
      ∃ H : Subgroup E, M ⟨k - n, by omega⟩ ≤ H ∧
        H ⊔ M (Fin.last k) = ⊤ ∧
        H ⊓ M (Fin.last k) = M ⟨k - n, by omega⟩ ∧
        Group.IsNilpotent (H ⧸ (M ⟨k - n, by omega⟩).subgroupOf H) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨⊤, le_top, top_sup_eq _, ?_, ?_⟩
      · have hl : (⟨k - 0, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; simp
        rw [hl, top_inf_eq]
      · have hl : (⟨k - 0, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; simp
        rw [hl]
        let φ : E ⧸ M (Fin.last k) →* (⊤ : Subgroup E) ⧸ (M (Fin.last k)).subgroupOf ⊤ :=
          QuotientGroup.lift (M (Fin.last k))
            ((QuotientGroup.mk' ((M (Fin.last k)).subgroupOf ⊤)).comp
              Subgroup.topEquiv.symm.toMonoidHom)
            fun a ha ↦ by
              change QuotientGroup.mk' ((M (Fin.last k)).subgroupOf ⊤) ⟨a, trivial⟩ = 1
              rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact ha
        have hφ_surj : Function.Surjective φ := fun q ↦ by
          obtain ⟨⟨a, _⟩, rfl⟩ := QuotientGroup.mk_surjective q
          exact ⟨QuotientGroup.mk a, rfl⟩
        exact Group.nilpotent_of_surjective φ hφ_surj
    | succ n ih =>
      intro hn
      obtain ⟨H, hMle, hHsup, hHinf, hHnil⟩ := ih (by omega)
      let m : Fin k := ⟨k - (n + 1), by omega⟩
      have hm_succ : m.succ = ⟨k - n, by omega⟩ := by ext; simp [m]; omega
      have hMle' : M m.succ ≤ H := hm_succ ▸ hMle
      have hHnil' : Group.IsNilpotent (H ⧸ (M m.succ).subgroupOf H) := hm_succ ▸ hHnil
      obtain ⟨⟨C, hCsup, hCinf⟩, _⟩ := hstep_single m H hMle' hHsup hHnil'
      let H' : Subgroup E := C.map H.subtype
      have hM_le_H' : M m.castSucc ≤ H' := fun u hu ↦ by
        have huH : u ∈ H := hMle' (hMmono m hu)
        have huC : (⟨u, huH⟩ : H) ∈ C := by
          have : (⟨u, huH⟩ : H) ∈ C ⊓ (M m.succ).subgroupOf H := by rw [hCinf]; exact hu
          exact this.1
        exact ⟨⟨u, huH⟩, huC, rfl⟩
      have hH'_sup_M : H' ⊔ M m.succ = H := by
        refine le_antisymm (sup_le (by rintro _ ⟨a, _, rfl⟩; exact a.property) hMle') fun g hgH ↦ ?_
        have hMn1 : (M m.succ).Normal := hMnorm m.succ
        have : ((M m.succ).subgroupOf H).Normal := Subgroup.normal_subgroupOf
        have h1 : (⟨g, hgH⟩ : H) ∈ C ⊔ (M m.succ).subgroupOf H := by rw [hCsup]; trivial
        obtain ⟨c, hcC, u, huM, hcu⟩ := mem_sup_of_normal h1
        have hg : g = c.val * u.val := (congrArg Subtype.val hcu).symm
        rw [hg]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨c, hcC, rfl⟩) (Subgroup.mem_sup_right huM)
      have hH'_sup_last : H' ⊔ M (Fin.last k) = ⊤ := by
        have hMs_le : M m.succ ≤ M (Fin.last k) := by
          rw [hm_succ, ← hHinf]; exact inf_le_right
        have h1 : H ≤ H' ⊔ M (Fin.last k) := by
          rw [← hH'_sup_M]
          exact sup_le le_sup_left (hMs_le.trans le_sup_right)
        exact eq_top_iff.mpr (hHsup ▸ sup_le h1 le_sup_right)
      have hH'_inf_last : H' ⊓ M (Fin.last k) = M m.castSucc := by
        refine le_antisymm ?_ (le_inf hM_le_H' (by
          have : M m.succ ≤ M (Fin.last k) := by rw [hm_succ, ← hHinf]; exact inf_le_right
          exact (hMmono m).trans this))
        rintro g ⟨⟨c, hcC, rfl⟩, hcM⟩
        have hcMs : c.val ∈ M m.succ := by
          rw [hm_succ, ← hHinf]; exact ⟨c.property, hcM⟩
        have : c ∈ C ⊓ (M m.succ).subgroupOf H := ⟨hcC, hcMs⟩
        rw [hCinf] at this
        exact this
      have hH'_nil : Group.IsNilpotent (H' ⧸ (M m.castSucc).subgroupOf H') := by
        have hH'le : H' ≤ H := by rintro _ ⟨a, _, rfl⟩; exact a.property
        let ψ : H' ⧸ (M m.castSucc).subgroupOf H' →* H ⧸ (M m.succ).subgroupOf H :=
          QuotientGroup.lift ((M m.castSucc).subgroupOf H')
            ((QuotientGroup.mk' ((M m.succ).subgroupOf H)).comp
              { toFun := fun a ↦ ⟨a.val, hH'le a.property⟩
                map_one' := rfl
                map_mul' := fun _ _ ↦ rfl })
            fun a ha ↦ by
              change QuotientGroup.mk' _ _ = 1
              rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
              exact hMmono m ha
        have hψ_inj : Function.Injective ψ := by
          rw [injective_iff_map_eq_one]
          intro q hq
          obtain ⟨⟨g, ⟨c, hcC, rfl⟩⟩, rfl⟩ := QuotientGroup.mk_surjective q
          rw [QuotientGroup.eq_one_iff]
          have h1 : c.val ∈ M m.succ := by
            change QuotientGroup.mk' ((M m.succ).subgroupOf H) c = 1 at hq
            rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hq
          have : c ∈ C ⊓ (M m.succ).subgroupOf H := ⟨hcC, h1⟩
          rw [hCinf] at this
          exact this
        rw [Subgroup.nilpotent_iff_lowerCentralSeries] at hHnil' ⊢
        obtain ⟨d, hd⟩ := hHnil'
        refine ⟨d, eq_bot_iff.mpr fun q hq ↦ ?_⟩
        have h1 : ψ q ∈
            Subgroup.lowerCentralSeries (⊤ : Subgroup (H ⧸ (M m.succ).subgroupOf H)) d := by
          have hle : (Subgroup.lowerCentralSeries
              (⊤ : Subgroup (H' ⧸ (M m.castSucc).subgroupOf H')) d).map ψ ≤
              Subgroup.lowerCentralSeries (⊤ : Subgroup (H ⧸ (M m.succ).subgroupOf H)) d := by
            rw [Subgroup.map_lowerCentralSeries]
            exact Subgroup.lowerCentralSeries_mono d le_top
          exact hle ⟨q, hq, rfl⟩
        rw [hd, Subgroup.mem_bot] at h1
        rw [Subgroup.mem_bot]
        exact hψ_inj (h1.trans (map_one ψ).symm)
      exact ⟨H', hM_le_H', hH'_sup_last, hH'_inf_last, hH'_nil⟩
  -- Part 1: Existence from n = k!
  have hex : ∃ C : Subgroup E, C ⊔ M (Fin.last k) = ⊤ ∧ C ⊓ M (Fin.last k) = ⊥ := by
    obtain ⟨H, _, hsup, hinf, _⟩ := hex_desc k le_rfl
    have h0 : (⟨k - k, by omega⟩ : Fin (k + 1)) = 0 := by ext; simp
    rw [h0, hM0] at hinf
    exact ⟨H, hsup, hinf⟩
  -- Part 2: Conjugacy by descending induction on n = 0, ..., k!
  have hconj : ∀ C₁ C₂ : Subgroup E, C₁ ⊔ M (Fin.last k) = ⊤ → C₁ ⊓ M (Fin.last k) = ⊥ →
      C₂ ⊔ M (Fin.last k) = ⊤ → C₂ ⊓ M (Fin.last k) = ⊥ →
      ∃ u ∈ M (Fin.last k), C₁.map (MulAut.conj u).toMonoidHom = C₂ := by
    intro C₁ C₂ h1s h1i h2s h2i
    have hdesc : ∀ n : ℕ, n ≤ k →
        ∃ u ∈ M (Fin.last k),
          C₁.map (MulAut.conj u).toMonoidHom ⊔ M ⟨k - n, by omega⟩ =
            C₂ ⊔ M ⟨k - n, by omega⟩ := by
      intro n
      induction n with
      | zero =>
        intro _
        have hl : (⟨k - 0, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; simp
        refine ⟨1, (M (Fin.last k)).one_mem, ?_⟩
        rw [hl]
        have hmap1 : C₁.map (MulAut.conj (1 : E)).toMonoidHom = C₁ := by
          ext g; simp
        rw [hmap1, h1s, h2s]
      | succ n ih =>
        intro hn
        obtain ⟨u₁, hu₁M, heq₁⟩ := ih (by omega)
        let m : Fin k := ⟨k - (n + 1), by omega⟩
        have hm_succ : m.succ = ⟨k - n, by omega⟩ := by ext; simp [m]; omega
        let C₁' := C₁.map (MulAut.conj u₁).toMonoidHom
        let H : Subgroup E := C₂ ⊔ M m.succ
        have hH_eq : C₁' ⊔ M m.succ = H := by
          change C₁' ⊔ M m.succ = C₂ ⊔ M m.succ
          rw [hm_succ]; exact heq₁
        have hMle : M m.succ ≤ H := le_sup_right
        have hHsup : H ⊔ M (Fin.last k) = ⊤ := eq_top_iff.mpr (h2s ▸
          sup_le (le_sup_left.trans le_sup_left) le_sup_right)
        have hMle_last : M m.succ ≤ M (Fin.last k) := by
          have hmon : ∀ a b : Fin (k + 1), a ≤ b → M a ≤ M b := by
            intro a b hab
            obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hab)
            induction t generalizing b with
            | zero => have : a = b := Fin.ext (by omega); rw [this]
            | succ t iht =>
              let b' : Fin k := ⟨a.val + t, by omega⟩
              have hb' : b'.succ = b := Fin.ext (by simp [b']; omega)
              exact (iht b'.castSucc (Fin.le_def.mpr (by simp [b'])) (by simp [b'])).trans
                (hb' ▸ hMmono b')
          exact hmon m.succ (Fin.last k) (Fin.le_last _)
        have hMn1 : (M m.succ).Normal := hMnorm m.succ
        have hMn0 : (M m.castSucc).Normal := hMnorm m.castSucc
        have hHnil : Group.IsNilpotent (H ⧸ (M m.succ).subgroupOf H) := by
          let ψ : H ⧸ (M m.succ).subgroupOf H →* E ⧸ M (Fin.last k) :=
            QuotientGroup.lift ((M m.succ).subgroupOf H)
              ((QuotientGroup.mk' (M (Fin.last k))).comp H.subtype)
              fun a ha ↦ by
                change QuotientGroup.mk' (M (Fin.last k)) a.val = 1
                rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
                exact hMle_last ha
          have hψ_inj : Function.Injective ψ := by
            rw [injective_iff_map_eq_one]
            intro q hq
            obtain ⟨⟨g, hgH⟩, rfl⟩ := QuotientGroup.mk_surjective q
            rw [QuotientGroup.eq_one_iff]
            have hgM : g ∈ M (Fin.last k) := by
              change QuotientGroup.mk' (M (Fin.last k)) g = 1 at hq
              rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hq
            have hgH' : g ∈ C₂ ⊔ M m.succ := hgH
            obtain ⟨c, hcC₂, v, hvM, rfl⟩ := mem_sup_of_normal hgH'
            have hcM : c ∈ M (Fin.last k) := by
              have : c = (c * v) * v⁻¹ := by group
              rw [this]
              exact (M (Fin.last k)).mul_mem hgM ((M (Fin.last k)).inv_mem (hMle_last hvM))
            have hc1 : c = 1 := Subgroup.mem_bot.mp (h2i ▸ ⟨hcC₂, hcM⟩)
            change c * v ∈ M m.succ
            rw [hc1, one_mul]; exact hvM
          rw [Subgroup.nilpotent_iff_lowerCentralSeries] at hnil ⊢
          obtain ⟨d, hd⟩ := hnil
          refine ⟨d, eq_bot_iff.mpr fun q hq ↦ ?_⟩
          have h1 : ψ q ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup (E ⧸ M (Fin.last k))) d := by
            have hle : (Subgroup.lowerCentralSeries
                (⊤ : Subgroup (H ⧸ (M m.succ).subgroupOf H)) d).map ψ ≤
                Subgroup.lowerCentralSeries (⊤ : Subgroup (E ⧸ M (Fin.last k))) d := by
              rw [Subgroup.map_lowerCentralSeries]
              exact Subgroup.lowerCentralSeries_mono d le_top
            exact hle ⟨q, hq, rfl⟩
          rw [hd, Subgroup.mem_bot] at h1
          rw [Subgroup.mem_bot]
          exact hψ_inj (h1.trans (map_one ψ).symm)
        have hC₁'_inf : C₁' ⊓ M (Fin.last k) = ⊥ := eq_bot_iff.mpr fun g ⟨⟨a, ha₁, hag⟩, hgM⟩ ↦ by
          have haM : a ∈ M (Fin.last k) := by
            have : a = u₁⁻¹ * g * u₁ := by
              rw [← hag]; change a = u₁⁻¹ * (u₁ * a * u₁⁻¹) * u₁; group
            rw [this]; simpa using hMlast_n.conj_mem g hgM u₁⁻¹
          have ha1 : a = 1 := Subgroup.mem_bot.mp (h1i ▸ ⟨ha₁, haM⟩)
          rw [Subgroup.mem_bot, ← hag, ha1, map_one]
        let K₁ : Subgroup H := (C₁' ⊔ M m.castSucc).subgroupOf H
        let K₂ : Subgroup H := (C₂ ⊔ M m.castSucc).subgroupOf H
        have hK_props : ∀ (K : Subgroup E), K ⊔ M m.succ = H → K ⊓ M (Fin.last k) = ⊥ →
            (K ⊔ M m.castSucc).subgroupOf H ⊔ (M m.succ).subgroupOf H = ⊤ ∧
            (K ⊔ M m.castSucc).subgroupOf H ⊓ (M m.succ).subgroupOf H =
              (M m.castSucc).subgroupOf H := by
          intro K hKH hKi
          constructor
          · refine eq_top_iff.mpr fun a _ ↦ ?_
            have ha : a.val ∈ K ⊔ M m.succ := hKH.symm ▸ a.property
            obtain ⟨c, hcK, v, hvM, hcv⟩ := mem_sup_of_normal ha
            have hcH : c ∈ H := hKH ▸ Subgroup.mem_sup_left hcK
            have hvH : v ∈ H := hMle hvM
            have heq : a = ⟨c, hcH⟩ * ⟨v, hvH⟩ := Subtype.ext hcv.symm
            rw [heq]
            exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.mem_sup_left hcK))
              (Subgroup.mem_sup_right hvM)
          · refine le_antisymm ?_
              (le_inf (fun a ha ↦ Subgroup.mem_sup_right ha) (fun a ha ↦ hMmono m ha))
            rintro ⟨g, hgH⟩ ⟨hgKM, hgM⟩
            have hgKM' : g ∈ K ⊔ M m.castSucc := hgKM
            obtain ⟨c, hcK, v, hvM0, rfl⟩ := mem_sup_of_normal hgKM'
            have hcM : c ∈ M (Fin.last k) := by
              have : c = (c * v) * v⁻¹ := by group
              rw [this]; exact (M (Fin.last k)).mul_mem (hMle_last hgM)
                ((M (Fin.last k)).inv_mem (hMle_last (hMmono m hvM0)))
            have hc1 : c = 1 := Subgroup.mem_bot.mp (hKi ▸ ⟨hcK, hcM⟩)
            change c * v ∈ M m.castSucc
            rw [hc1, one_mul]; exact hvM0
        obtain ⟨hK₁s, hK₁i⟩ := hK_props C₁' hH_eq hC₁'_inf
        obtain ⟨hK₂s, hK₂i⟩ := hK_props C₂ rfl h2i
        obtain ⟨_, hconj_m⟩ := hstep_single m H hMle hHsup hHnil
        obtain ⟨u₂, hu₂M, hconj_eq⟩ := hconj_m K₁ K₂ hK₁s hK₁i hK₂s hK₂i
        have hKmap : ∀ K : Subgroup E, K ≤ H →
            ((K ⊔ M m.castSucc).subgroupOf H).map H.subtype = K ⊔ M m.castSucc := by
          intro K hKle
          ext g
          simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hg
            have hgH : g ∈ H := (sup_le hKle ((hMmono m).trans hMle)) hg
            exact ⟨⟨g, hgH⟩, hg, rfl⟩
        rw [hKmap C₁' (hH_eq ▸ le_sup_left), hKmap C₂ le_sup_left] at hconj_eq
        refine ⟨u₂ * u₁, (M (Fin.last k)).mul_mem (hMle_last hu₂M) hu₁M, ?_⟩
        have hM0_conj : (M m.castSucc).map (MulAut.conj u₂).toMonoidHom = M m.castSucc := by
          ext g; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact hMn0.conj_mem a ha u₂
          · intro hg; refine ⟨u₂⁻¹ * g * u₂, ?_, by group⟩
            simpa using hMn0.conj_mem g hg u₂⁻¹
        have hcomp : (MulAut.conj (u₂ * u₁)).toMonoidHom =
            (MulAut.conj u₂).toMonoidHom.comp (MulAut.conj u₁).toMonoidHom := by
          ext g; simp [MulAut.conj_apply, mul_assoc]
        have hm_cs : m.castSucc = ⟨k - (n + 1), by omega⟩ := rfl
        rw [← hm_cs, hcomp, ← Subgroup.map_map]
        calc (C₁'.map (MulAut.conj u₂).toMonoidHom) ⊔ M m.castSucc
            = (C₁'.map (MulAut.conj u₂).toMonoidHom) ⊔
                (M m.castSucc).map (MulAut.conj u₂).toMonoidHom := by rw [hM0_conj]
          _ = (C₁' ⊔ M m.castSucc).map (MulAut.conj u₂).toMonoidHom :=
              (Subgroup.map_sup _ _ _).symm
          _ = C₂ ⊔ M m.castSucc := hconj_eq
    obtain ⟨u, huM, heq⟩ := hdesc k le_rfl
    have h0 : (⟨k - k, by omega⟩ : Fin (k + 1)) = 0 := by ext; simp
    rw [h0, hM0, sup_bot_eq, sup_bot_eq] at heq
    exact ⟨u, huM, heq⟩
  -- Part 3: Self-normalization of every complement C!
  have hnorm : ∀ C : Subgroup E, C ⊔ M (Fin.last k) = ⊤ → C ⊓ M (Fin.last k) = ⊥ →
      Subgroup.normalizer (C : Set E) = C := by
    intro C hCsup hCinf
    refine le_antisymm ?_ Subgroup.le_normalizer
    intro g hgN
    have hg_in : g ∈ C ⊔ M (Fin.last k) := by rw [hCsup]; trivial
    obtain ⟨c, hcC, u, huM, rfl⟩ := mem_sup_of_normal hg_in
    have huN : u ∈ Subgroup.normalizer (C : Set E) := by
      have : u = c⁻¹ * (c * u) := by group
      rw [this]
      exact (Subgroup.normalizer (C : Set E)).mul_mem
        ((Subgroup.normalizer (C : Set E)).inv_mem (Subgroup.le_normalizer hcC)) hgN
    have hu_comm_C : ∀ a ∈ C, ⁅a, u⁆ = 1 := fun a haC ↦ by
      have h1 : ⁅a, u⁆ ∈ C := by
        rw [commutatorElement_def]
        have hu_a : u * a⁻¹ * u⁻¹ ∈ C :=
          (Subgroup.mem_normalizer_iff.mp huN a⁻¹).mp (C.inv_mem haC)
        have : a * u * a⁻¹ * u⁻¹ = a * (u * a⁻¹ * u⁻¹) := by group
        rw [this]; exact C.mul_mem haC hu_a
      have h2 : ⁅a, u⁆ ∈ M (Fin.last k) := by
        rw [commutatorElement_def]
        exact (M (Fin.last k)).mul_mem (hMlast_n.conj_mem u huM a)
          ((M (Fin.last k)).inv_mem huM)
      exact Subgroup.mem_bot.mp (hCinf ▸ ⟨h1, h2⟩)
    -- Descending induction: u ∈ M ⟨k - n, _⟩ for all n ≤ k!
    have hu_desc : ∀ n : ℕ, n ≤ k → u ∈ M ⟨k - n, by omega⟩ := by
      intro n
      induction n with
      | zero =>
        intro _
        have hl : (⟨k - 0, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; simp
        rw [hl]; exact huM
      | succ n ih =>
        intro hn
        let m : Fin k := ⟨k - (n + 1), by omega⟩
        have hm_succ : m.succ = ⟨k - n, by omega⟩ := by ext; simp [m]; omega
        have hu_ms : u ∈ M m.succ := hm_succ ▸ ih (by omega)
        have hxm_in : x m ∈ C ⊔ M (Fin.last k) := by rw [hCsup]; trivial
        obtain ⟨cx, hcxC, ux, huxM, hxmeq⟩ := mem_sup_of_normal hxm_in
        have hcx_u : ⁅cx, u⁆ = 1 := hu_comm_C cx hcxC
        have hux_u : ⁅ux, u⁆ ∈ M m.castSucc := hMk_cent m ux huxM u hu_ms
        have hxm_u : ⁅x m, u⁆ ∈ M m.castSucc := by
          have hrel : ⁅cx * ux, u⁆ = (cx * ⁅ux, u⁆ * cx⁻¹) * ⁅cx, u⁆ := by
            simp only [commutatorElement_def]; group
          rw [← hxmeq, hrel, hcx_u, mul_one]
          exact (hMnorm m.castSucc).conj_mem _ hux_u cx
        exact hfix m u hu_ms hxm_u
    have hu1 : u = 1 := by
      have h1 := hu_desc k le_rfl
      have h0 : (⟨k - k, by omega⟩ : Fin (k + 1)) = 0 := by ext; simp
      rw [h0, hM0, Subgroup.mem_bot] at h1
      exact h1
    simpa [hu1] using hcC
  exact ⟨hex, hconj, hnorm⟩

end SplittingAndConjugacy

end PaperLib
