module

public import PaperLib.Analysis.BanachLocalTheory.PisierPruning

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.Compact

/-!
# Finite Ramsey Theorem, Spreading Norms, and Block Embeddings

This module provides the combinatorial and structural foundation for the interior-cotype branch
(`2 < cotypeIndex X < ∞`) of the Maurey--Pisier theorem:

1. **Finite hypergraph Ramsey theorem** (`ramsey_fin`): every `c`-coloring of the `r`-element
   subsets of a sufficiently large finite set admits a monochromatic subset of prescribed size `m`.
2. **Spreading norms** (`SpreadingNorm 𝕜`): normalized, spreading, suppression `1`-unconditional
   norms on finitely supported sequences `ℕ →₀ 𝕜`, together with positive multiplier contraction
   (`mulReal_le`), coordinatewise monotonicity on nonnegative real vectors (`mono_ofRealVec`),
   finite representability (`FinRepIn`), and cotype inheritance for pairwise disjoint vectors
   (`cotype_disjoint_sum`, `constBlock_ge_of_cotype`).
3. **Block embeddings** (`contigBlock`, `stretchBlock`, `repBlock`, `contigNorm`,
   `interleaveNorm`): exact associativity `contigBlock (m * n) (repBlock m n a) u =
   contigBlock n a (stretchBlock m u)`, plus preservation of spreading, suppression
   `1`-unconditionality, `ζ`-unconditionality, and finite representability in `X`.
4. **Ultrafilter limits** (`SpreadingNorm.ultrafilterLimit`): preserves all `SpreadingNorm` axioms,
   `IsPhaseUncond ζ`, and `FinRepIn X`.
-/

public section

noncomputable section

open Filter Finset Real
open scoped BigOperators ENNReal NNReal Topology

namespace TauCeti

/-! ### Section 1: Finite hypergraph Ramsey theorem -/

section Ramsey

private theorem ramsey_fin_asym :
    ∀ (r c : ℕ) (m : Fin c → ℕ),
      ∃ R : ℕ, ∀ f : Finset (Fin R) → Fin c,
        ∃ (col : Fin c) (H : Finset (Fin R)),
          H.card = m col ∧ ∀ s ⊆ H, s.card = r → f s = col
  | 0, c, m => by
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · exact ⟨0, fun f ↦ (f ∅).elim0⟩
    · refine ⟨(univ : Finset (Fin c)).sup m, fun f ↦ ?_⟩
      let col := f ∅
      have hle : m col ≤ (univ : Finset (Fin c)).sup m := le_sup (mem_univ col)
      let H : Finset (Fin ((univ : Finset (Fin c)).sup m)) :=
        (univ : Finset (Fin (m col))).map (Fin.castLEEmb hle)
      refine ⟨col, H, by simp [H], fun s _ hs0 ↦ ?_⟩
      rw [card_eq_zero.1 hs0]
  | r + 1, c, m => by
    suffices hstep : ∀ (S : ℕ) (m : Fin c → ℕ), ∑ i : Fin c, m i = S →
        ∃ R : ℕ, ∀ f : Finset (Fin R) → Fin c,
          ∃ (col : Fin c) (H : Finset (Fin R)),
            H.card = m col ∧ ∀ s ⊆ H, s.card = r + 1 → f s = col from
      hstep (∑ i : Fin c, m i) m rfl
    intro S
    induction S using Nat.strong_induction_on with
    | ind S ihS =>
      intro m hmS
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · exact ⟨0, fun f ↦ (f ∅).elim0⟩
      by_cases hzero : ∃ col : Fin c, m col = 0
      · obtain ⟨col, hcol⟩ := hzero
        exact ⟨0, fun _ ↦ ⟨col, ∅, by simp [hcol], fun s hs hs1 ↦ by
          have hs0 : s = ∅ := subset_empty.1 hs
          rw [hs0] at hs1; simp at hs1⟩⟩
      push Not at hzero
      have hm_pos : ∀ i : Fin c, 0 < m i := fun i ↦ Nat.pos_of_ne_zero (hzero i)
      have hrec : ∀ j : Fin c, ∃ Rj : ℕ, ∀ g : Finset (Fin Rj) → Fin c,
          ∃ (col' : Fin c) (H' : Finset (Fin Rj)),
            H'.card = Function.update m j (m j - 1) col' ∧
              ∀ s ⊆ H', s.card = r + 1 → g s = col' := by
        intro j
        have hlt : ∑ i : Fin c, Function.update m j (m j - 1) i < S := by
          rw [← hmS]
          have hsum_eq : ∑ i : Fin c, Function.update m j (m j - 1) i + 1 = ∑ i : Fin c, m i := by
            rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ m (mem_univ j)]
            have hcongr : ∑ x ∈ univ.erase j, Function.update m j (m j - 1) x =
                ∑ x ∈ univ.erase j, m x :=
              sum_congr rfl fun x hx ↦ Function.update_of_ne (mem_erase.1 hx).1 _ _
            rw [hcongr, Function.update_self]
            have := hm_pos j
            omega
          omega
        exact ihS _ hlt _ rfl
      choose Rj hRj using hrec
      let M : ℕ := (univ : Finset (Fin c)).sup Rj
      obtain ⟨N, hN⟩ := ramsey_fin_asym r c (fun _ ↦ M)
      refine ⟨N + 1, fun f ↦ ?_⟩
      let v₀ : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
      let f' : Finset (Fin N) → Fin c := fun s ↦ f (insert v₀ (s.map Fin.castSuccEmb))
      obtain ⟨col, A, hA_card, hA_mono⟩ := hN f'
      have hRcol_le : Rj col ≤ A.card := by
        rw [hA_card]; exact le_sup (mem_univ col)
      let eA : Fin A.card ↪o Fin N := A.orderEmbOfFin rfl
      let ι : Fin (Rj col) ↪ Fin N :=
        (Fin.castLEEmb hRcol_le).trans eA.toEmbedding
      let ι' : Fin (Rj col) ↪ Fin (N + 1) := ι.trans Fin.castSuccEmb
      have hι_mem : ∀ x, ι x ∈ A := fun x ↦ orderEmbOfFin_mem A rfl _
      have hv₀_notMem : ∀ x, ι' x ≠ v₀ := fun x h ↦ by
        have h1 : (ι x : ℕ) = N := congrArg Fin.val h
        exact (ι x).isLt.ne h1
      let g : Finset (Fin (Rj col)) → Fin c := fun s ↦ f (s.map ι')
      obtain ⟨col', H', hH'_card, hH'_mono⟩ := hRj col g
      let H₁ : Finset (Fin (N + 1)) := H'.map ι'
      have hH₁_card : H₁.card = H'.card := card_map _
      have hv₀_not_H₁ : v₀ ∉ H₁ := fun hv ↦ by
        obtain ⟨x, _, hx⟩ := Finset.mem_map.1 hv
        exact hv₀_notMem x hx
      have hH₁_mono : ∀ s ⊆ H₁, s.card = r + 1 → f s = col' := by
        intro s hs hscard
        let s' : Finset (Fin (Rj col)) := H'.filter (fun x ↦ ι' x ∈ s)
        have hs_eq : s = s'.map ι' := by
          ext y
          simp only [Finset.mem_map, mem_filter, s']
          constructor
          · intro hy
            obtain ⟨x, hxH', rfl⟩ := Finset.mem_map.1 (hs hy)
            exact ⟨x, ⟨hxH', hy⟩, rfl⟩
          · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
        have hs'_card : s'.card = r + 1 := by
          rw [hs_eq, card_map] at hscard; exact hscard
        rw [hs_eq]
        exact hH'_mono s' (filter_subset _ _) hs'_card
      by_cases hcc : col' = col
      · rw [hcc] at hH'_card hH₁_mono
        refine ⟨col, insert v₀ H₁, ?_, ?_⟩
        · rw [card_insert_of_notMem hv₀_not_H₁, hH₁_card, hH'_card, Function.update_self]
          have := hm_pos col; omega
        · intro s hs hscard
          by_cases hv : v₀ ∈ s
          · let t : Finset (Fin (N + 1)) := s.erase v₀
            have ht_sub : t ⊆ H₁ := fun y hy ↦ by
              have hys : y ∈ s := mem_of_mem_erase hy
              rcases mem_insert.1 (hs hys) with rfl | hyH₁
              · exact absurd rfl (ne_of_mem_erase hy)
              · exact hyH₁
            let t₀ : Finset (Fin N) := A.filter (fun z ↦ Fin.castSuccEmb z ∈ t)
            have ht_eq : t = t₀.map Fin.castSuccEmb := by
              ext y
              simp only [Finset.mem_map, mem_filter, t₀]
              constructor
              · intro hy
                obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 (ht_sub hy)
                exact ⟨ι x, ⟨hι_mem x, hy⟩, rfl⟩
              · rintro ⟨z, ⟨_, hz⟩, rfl⟩; exact hz
            have ht₀_card : t₀.card = r := by
              have htc : t.card = r := by
                dsimp [t]; rw [card_erase_of_mem hv, hscard]; rfl
              rw [ht_eq, card_map] at htc; exact htc
            have hs_eq : s = insert v₀ (t₀.map Fin.castSuccEmb) := by
              rw [← ht_eq, insert_erase hv]
            rw [hs_eq]
            exact hA_mono t₀ (filter_subset _ _) ht₀_card
          · exact hH₁_mono s (fun y hy ↦ by
              rcases mem_insert.1 (hs hy) with rfl | hyH₁
              · exact absurd hy hv
              · exact hyH₁) hscard
      · refine ⟨col', H₁, ?_, hH₁_mono⟩
        rw [hH₁_card, hH'_card, Function.update_of_ne hcc]

/-- Symmetric finite hypergraph Ramsey theorem: for every `r, c, m : ℕ`, there exists `R : ℕ` such
that every `c`-coloring of the `r`-subsets of `Fin R` admits a monochromatic subset of size `m`. -/
theorem ramsey_fin (r c m : ℕ) :
    ∃ R : ℕ, ∀ f : Finset (Fin R) → Fin c,
      ∃ (H : Finset (Fin R)) (col : Fin c),
        H.card = m ∧ ∀ s ⊆ H, s.card = r → f s = col := by
  obtain ⟨R, hR⟩ := ramsey_fin_asym r c (fun _ ↦ m)
  exact ⟨R, fun f ↦ let ⟨col, H, hH, hmono⟩ := hR f; ⟨H, col, hH, hmono⟩⟩

end Ramsey

/-! ### Section 2: Spreading norms, block embeddings, and cotype inheritance -/

section SpreadingNormDef

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Embed a finite tuple `a : Fin n → 𝕜` into `ℕ →₀ 𝕜` supported on `range n`. -/
def finToFinsupp {n : ℕ} (a : Fin n → 𝕜) : ℕ →₀ 𝕜 :=
  ∑ i : Fin n, Finsupp.single (i : ℕ) (a i)

lemma finToFinsupp_apply {n : ℕ} (a : Fin n → 𝕜) (k : ℕ) :
    finToFinsupp a k = if h : k < n then a ⟨k, h⟩ else 0 := by
  simp only [finToFinsupp, sum_apply, Finsupp.single_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb
      simp [Fin.ext_iff.not.1 hb.symm]
    · intro h; exact absurd (mem_univ _) h
  · refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [show k ≠ (b : ℕ) by omega]

lemma finToFinsupp_zero (n : ℕ) : finToFinsupp (0 : Fin n → 𝕜) = 0 := by
  ext k; simp [finToFinsupp_apply]

lemma finToFinsupp_add {n : ℕ} (a b : Fin n → 𝕜) :
    finToFinsupp (a + b) = finToFinsupp a + finToFinsupp b := by
  ext k; simp only [add_apply, finToFinsupp_apply, Pi.add_apply]
  split_ifs <;> simp

lemma finToFinsupp_smul {n : ℕ} (c : 𝕜) (a : Fin n → 𝕜) :
    finToFinsupp (c • a) = c • finToFinsupp a := by
  ext k; simp only [smul_apply, finToFinsupp_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma finToFinsupp_sub {n : ℕ} (a b : Fin n → 𝕜) :
    finToFinsupp (a - b) = finToFinsupp a - finToFinsupp b := by
  ext k; simp only [sub_apply, finToFinsupp_apply, Pi.sub_apply]
  split_ifs <;> simp

lemma finToFinsupp_support_subset {n : ℕ} (a : Fin n → 𝕜) :
    (finToFinsupp a).support ⊆ range n := by
  intro k hk
  rw [Finsupp.mem_support_iff, finToFinsupp_apply] at hk
  rw [mem_range]
  by_contra! h
  exact hk (by simp [not_lt.2 h])

end SpreadingNormDef

/-- Indicator vector `∑ i ∈ S, e_i` in `ℕ →₀ 𝕜`. -/
def indicatorVec (𝕜 : Type*) [RCLike 𝕜] (S : Finset ℕ) : ℕ →₀ 𝕜 :=
  ∑ i ∈ S, Finsupp.single i (1 : 𝕜)

/-- Constant block `R_m = ∑_{i < m} e_i` in `ℕ →₀ 𝕜`. -/
def constBlock (𝕜 : Type*) [RCLike 𝕜] (m : ℕ) : ℕ →₀ 𝕜 :=
  indicatorVec 𝕜 (range m)

section SpreadingNormDef

variable {𝕜 : Type*} [RCLike 𝕜]

lemma indicatorVec_apply (S : Finset ℕ) (k : ℕ) :
    indicatorVec 𝕜 S k = if k ∈ S then 1 else 0 := by
  simp only [indicatorVec, sum_apply, Finsupp.single_apply]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro h; exact absurd hk h
  · refine Finset.sum_eq_zero fun b hb ↦ ?_
    simp [show k ≠ b by rintro rfl; exact hk hb]

@[simp] lemma indicatorVec_support (S : Finset ℕ) : (indicatorVec 𝕜 S).support = S := by
  ext k
  simp [Finsupp.mem_support_iff, indicatorVec_apply]

@[simp] lemma constBlock_zero : constBlock 𝕜 0 = 0 := by
  simp [constBlock, indicatorVec]

lemma constBlock_one : constBlock 𝕜 1 = Finsupp.single 0 (1 : 𝕜) := by
  simp [constBlock, indicatorVec]

lemma constBlock_apply (m k : ℕ) :
    constBlock 𝕜 m k = if k < m then 1 else 0 := by
  simp [constBlock, indicatorVec_apply, mem_range]

@[simp] lemma constBlock_support (m : ℕ) : (constBlock 𝕜 m).support = range m := by
  rw [constBlock, indicatorVec_support]

/-- Real coordinatewise multiplication `(mulReal c a) i = (c i : 𝕜) * a i`. -/
def mulReal (c : ℕ → ℝ) (a : ℕ →₀ 𝕜) : ℕ →₀ 𝕜 :=
  Finsupp.onFinset a.support (fun i ↦ ((c i : ℝ) : 𝕜) * a i) fun i hi ↦ by
    rw [Finsupp.mem_support_iff]
    intro h0
    exact hi (by simp [h0])

lemma mulReal_apply (c : ℕ → ℝ) (a : ℕ →₀ 𝕜) (i : ℕ) :
    mulReal c a i = ((c i : ℝ) : 𝕜) * a i := by
  simp [mulReal, Finsupp.onFinset_apply]

/-- Phase multiplication `(mulPhase ζ s a) i = ζ ^ (s i) * a i`. -/
def mulPhase (ζ : 𝕜) (s : ℕ → ℕ) (a : ℕ →₀ 𝕜) : ℕ →₀ 𝕜 :=
  Finsupp.onFinset a.support (fun i ↦ ζ ^ (s i) * a i) fun i hi ↦ by
    rw [Finsupp.mem_support_iff]
    intro h0
    exact hi (by simp [h0])

lemma mulPhase_apply (ζ : 𝕜) (s : ℕ → ℕ) (a : ℕ →₀ 𝕜) (i : ℕ) :
    mulPhase ζ s a i = ζ ^ (s i) * a i := by
  simp [mulPhase, Finsupp.onFinset_apply]

end SpreadingNormDef

/-- Embed a real finitely supported vector into `ℕ →₀ 𝕜`. -/
def ofRealVec (𝕜 : Type*) [RCLike 𝕜] (f : ℕ →₀ ℝ) : ℕ →₀ 𝕜 :=
  f.mapRange ((↑) : ℝ → 𝕜) (map_zero _)

lemma ofRealVec_apply {𝕜 : Type*} [RCLike 𝕜] (f : ℕ →₀ ℝ) (i : ℕ) :
    ofRealVec 𝕜 f i = ((f i : ℝ) : 𝕜) := by
  simp [ofRealVec]

/-- A normalized, spreading, suppression `1`-unconditional norm on `ℕ →₀ 𝕜`. -/
structure SpreadingNorm (𝕜 : Type*) [RCLike 𝕜] where
  /-- The underlying seminorm/norm function on finitely supported sequences `ℕ →₀ 𝕜`. -/
  toFun : (ℕ →₀ 𝕜) → ℝ
  nonneg' : ∀ a, 0 ≤ toFun a
  zero' : toFun 0 = 0
  triangle' : ∀ a b, toFun (a + b) ≤ toFun a + toFun b
  smul' : ∀ (c : 𝕜) (a : ℕ →₀ 𝕜), toFun (c • a) = ‖c‖ * toFun a
  single_one' : toFun (Finsupp.single 0 (1 : 𝕜)) = 1
  spreading' : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ a, toFun (a.mapDomain φ) = toFun a
  suppression' : ∀ (S : Finset ℕ) (a : ℕ →₀ 𝕜), toFun (a.filter (· ∈ S)) ≤ toFun a

section SpreadingNormDef

variable {𝕜 : Type*} [RCLike 𝕜]

instance : CoeFun (SpreadingNorm 𝕜) (fun _ ↦ (ℕ →₀ 𝕜) → ℝ) := ⟨SpreadingNorm.toFun⟩

namespace SpreadingNorm

variable (μ : SpreadingNorm 𝕜)

lemma nonneg (a : ℕ →₀ 𝕜) : 0 ≤ μ a := μ.nonneg' a

lemma map_zero : μ 0 = 0 := μ.zero'

lemma triangle (a b : ℕ →₀ 𝕜) : μ (a + b) ≤ μ a + μ b := μ.triangle' a b

lemma smul (c : 𝕜) (a : ℕ →₀ 𝕜) : μ (c • a) = ‖c‖ * μ a := μ.smul' c a

lemma single_one : μ (Finsupp.single 0 (1 : 𝕜)) = 1 := μ.single_one'

lemma spreading {φ : ℕ → ℕ} (hφ : StrictMono φ) (a : ℕ →₀ 𝕜) :
    μ (a.mapDomain φ) = μ a := μ.spreading' φ hφ a

lemma suppression (S : Finset ℕ) (a : ℕ →₀ 𝕜) :
    μ (a.filter (· ∈ S)) ≤ μ a := μ.suppression' S a

lemma neg (a : ℕ →₀ 𝕜) : μ (-a) = μ a := by
  have h : (-a) = (-1 : 𝕜) • a := by simp
  rw [h, μ.smul, norm_neg, norm_one, one_mul]

lemma sub_le (a b : ℕ →₀ 𝕜) : μ (a - b) ≤ μ a + μ b := by
  rw [sub_eq_add_neg]
  exact (μ.triangle a (-b)).trans (by rw [μ.neg])

lemma abs_sub_le (a b : ℕ →₀ 𝕜) : |μ a - μ b| ≤ μ (a - b) := by
  rw [abs_le]
  constructor
  · have h := μ.triangle (b - a) a
    rw [sub_add_cancel, ← neg_sub a b, μ.neg] at h
    linarith
  · have h := μ.triangle (a - b) b
    rw [sub_add_cancel] at h
    linarith

lemma sum_le {ι : Type*} (s : Finset ι) (f : ι → (ℕ →₀ 𝕜)) :
    μ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [μ.map_zero]
  | insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx]
    exact (μ.triangle _ _).trans (add_le_add le_rfl ih)

lemma single_one_at (k : ℕ) : μ (Finsupp.single k (1 : 𝕜)) = 1 := by
  have h : Finsupp.single k (1 : 𝕜) = (Finsupp.single 0 (1 : 𝕜)).mapDomain (fun n ↦ n + k) := by
    simp [Finsupp.mapDomain_single]
  rw [h, μ.spreading (fun _ _ hlt ↦ Nat.add_lt_add_right hlt k), μ.single_one]

lemma norm_apply_le (a : ℕ →₀ 𝕜) (k : ℕ) : ‖a k‖ ≤ μ a := by
  have hfilt : a.filter (· ∈ ({k} : Finset ℕ)) = a k • Finsupp.single k (1 : 𝕜) := by
    ext i
    simp only [Finsupp.filter_apply, mem_singleton, smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    split_ifs with h1
    · subst h1; simp
    · simp
  have h := μ.suppression {k} a
  rw [hfilt, μ.smul, μ.single_one_at, mul_one] at h
  exact h

lemma le_sum_norm (a : ℕ →₀ 𝕜) : μ a ≤ ∑ i ∈ a.support, ‖a i‖ := by
  have hsum : a = ∑ i ∈ a.support, a i • Finsupp.single i (1 : 𝕜) := by
    ext k
    simp only [sum_apply, smul_apply, Finsupp.single_apply, smul_eq_mul]
    by_cases hk : k ∈ a.support
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro h; exact absurd hk h
    · rw [Finsupp.notMem_support_iff.1 hk]
      refine (Finset.sum_eq_zero fun b hb ↦ ?_).symm
      simp [show k ≠ b by rintro rfl; exact hk hb]
  conv_lhs => rw [hsum]
  refine (μ.sum_le _ _).trans ?_
  refine sum_le_sum fun i _ ↦ ?_
  rw [μ.smul, μ.single_one_at, mul_one]

lemma indicatorVec_eq_constBlock (S : Finset ℕ) :
    μ (indicatorVec 𝕜 S) = μ (constBlock 𝕜 S.card) := by
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  let φ : ℕ → ℕ := fun n ↦ if h : n < S.card then e ⟨n, h⟩ else S.sup id + 1 + n
  have hφ : StrictMono φ := by
    intro a b hab
    dsimp [φ]
    split_ifs with ha hb hb
    · exact e.strictMono (Fin.mk_lt_mk.2 hab)
    · have hmem : e ⟨a, ha⟩ ∈ S := orderEmbOfFin_mem S rfl _
      have hle : e ⟨a, ha⟩ ≤ S.sup id := le_sup (f := id) hmem
      omega
    · omega
    · omega
  have hmap : (constBlock 𝕜 S.card).mapDomain φ = indicatorVec 𝕜 S := by
    ext k
    rw [indicatorVec_apply]
    by_cases hk : k ∈ S
    · have hk' : k ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hk
      obtain ⟨⟨i, hi⟩, rfl⟩ := hk'
      have hφi : φ i = e ⟨i, hi⟩ := by simp [φ, hi]
      rw [← hφi, Finsupp.mapDomain_apply_of_injective hφ.injective, constBlock,
        indicatorVec_apply]
      simp [hi, hφi, hk, mem_range]
    · by_cases hrange : k ∈ Set.range φ
      · obtain ⟨i, rfl⟩ := hrange
        rw [Finsupp.mapDomain_apply_of_injective hφ.injective, constBlock,
          indicatorVec_apply]
        have hi_ge : ¬i < S.card := fun hi ↦ by
          have hmem : e ⟨i, hi⟩ ∈ S := orderEmbOfFin_mem S rfl _
          have hφi : φ i = e ⟨i, hi⟩ := by simp [φ, hi]
          exact hk (hφi ▸ hmem)
        simp [hi_ge, hk, mem_range]
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hrange]
        simp [hk]
  rw [← hmap, μ.spreading hφ]

lemma constBlock_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    μ (constBlock 𝕜 m₁) ≤ μ (constBlock 𝕜 m₂) := by
  have hfilt : (constBlock 𝕜 m₂).filter (· ∈ range m₁) = constBlock 𝕜 m₁ := by
    ext k
    simp only [Finsupp.filter_apply, constBlock, indicatorVec_apply, mem_range]
    by_cases h1 : k < m₁
    · have h2 : k < m₂ := lt_of_lt_of_le h1 h
      simp [h1, h2]
    · simp [h1]
  rw [← hfilt]
  exact μ.suppression (range m₁) (constBlock 𝕜 m₂)

/-- Positive `[0, M]`-multiplier contraction via level-set decomposition from `suppression'`. -/
lemma mulReal_le {c : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (a : ℕ →₀ 𝕜)
    (hc : ∀ i ∈ a.support, 0 ≤ c i ∧ c i ≤ M) :
    μ (mulReal c a) ≤ M * μ a := by
  classical
  suffices hstrong : ∀ (k : ℕ) (c : ℕ → ℝ) (M : ℝ), 0 ≤ M →
      (a.support.filter (fun i ↦ 0 < c i)).card = k →
      (∀ i ∈ a.support, 0 ≤ c i ∧ c i ≤ M) →
      μ (mulReal c a) ≤ M * μ a from
    hstrong _ c M hM rfl hc
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro c M hM hk hc
    set S := a.support.filter (fun i ↦ 0 < c i)
    rcases S.eq_empty_or_nonempty with hS | hS
    · have hz : mulReal c a = 0 := by
        ext i
        rw [mulReal_apply, FunLike.coe_zero, Pi.zero_apply]
        by_cases hi : i ∈ a.support
        · have hnot : i ∉ S := by rw [hS]; simp
          have hle0 : c i ≤ 0 := not_lt.1 fun hpos ↦ hnot (mem_filter.2 ⟨hi, hpos⟩)
          have h0 : c i = 0 := le_antisymm hle0 (hc i hi).1
          simp [h0]
        · rw [Finsupp.notMem_support_iff.1 hi, mul_zero]
      rw [hz, μ.map_zero]
      exact mul_nonneg hM (μ.nonneg a)
    · obtain ⟨i₀, hi₀S, hi₀_min⟩ := exists_min_image S c hS
      set m := c i₀
      have hm_pos : 0 < m := (mem_filter.1 hi₀S).2
      have hm_le_M : m ≤ M := (hc i₀ (mem_filter.1 hi₀S).1).2
      let c' : ℕ → ℝ := fun i ↦ if i ∈ S then c i - m else 0
      have hdecomp : mulReal c a = ((m : ℝ) : 𝕜) • (a.filter (· ∈ S)) + mulReal c' a := by
        ext i
        simp only [add_apply, smul_apply, Finsupp.filter_apply, mulReal_apply,
          smul_eq_mul, c']
        by_cases hiS : i ∈ S
        · simp only [hiS, ↓reduceIte]
          rw [← add_mul, ← map_add, add_sub_cancel]
        · simp only [hiS, ↓reduceIte, mul_zero, zero_add]
          by_cases hi : i ∈ a.support
          · have hle0 : c i ≤ 0 := not_lt.1 fun hpos ↦ hiS (mem_filter.2 ⟨hi, hpos⟩)
            have h0 : c i = 0 := le_antisymm hle0 (hc i hi).1
            simp [h0]
          · rw [Finsupp.notMem_support_iff.1 hi, mul_zero, mul_zero]
      have hS'_ssub : a.support.filter (fun i ↦ 0 < c' i) ⊂ S := by
        rw [ssubset_iff_subset_ne]
        refine ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
        · have hpos : 0 < c' i := (mem_filter.1 hi).2
          by_contra hnot
          dsimp [c'] at hpos
          simp only [hnot, ↓reduceIte] at hpos
          exact lt_irrefl (0 : ℝ) hpos
        · have hi₀' : i₀ ∈ a.support.filter (fun i ↦ 0 < c' i) := by rw [heq]; exact hi₀S
          have hpos : 0 < c' i₀ := (mem_filter.1 hi₀').2
          dsimp [c', m] at hpos
          simp only [hi₀S, ↓reduceIte, sub_self] at hpos
          exact lt_irrefl (0 : ℝ) hpos
      have hcard_lt : (a.support.filter (fun i ↦ 0 < c' i)).card < k := by
        rw [← hk]; exact card_lt_card hS'_ssub
      have hc' : ∀ i ∈ a.support, 0 ≤ c' i ∧ c' i ≤ M - m := by
        intro i hi
        dsimp [c']
        split_ifs with hiS
        · exact ⟨sub_nonneg.2 (hi₀_min i hiS), sub_le_sub_right (hc i hi).2 m⟩
        · exact ⟨le_rfl, sub_nonneg.2 hm_le_M⟩
      have hrec := ih _ hcard_lt c' (M - m) (sub_nonneg.2 hm_le_M) rfl hc'
      calc μ (mulReal c a)
          ≤ μ (((m : ℝ) : 𝕜) • (a.filter (· ∈ S))) + μ (mulReal c' a) := by
              rw [hdecomp]; exact μ.triangle _ _
        _ = m * μ (a.filter (· ∈ S)) + μ (mulReal c' a) := by
              rw [μ.smul, RCLike.norm_ofReal, abs_of_pos hm_pos]
        _ ≤ m * μ a + (M - m) * μ a :=
              add_le_add (mul_le_mul_of_nonneg_left (μ.suppression S a) hm_pos.le) hrec
        _ = M * μ a := by ring

/-- Coordinatewise monotonicity on nonnegative real vectors. -/
lemma mono_ofRealVec {f g : ℕ →₀ ℝ} (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    μ (ofRealVec 𝕜 f) ≤ μ (ofRealVec 𝕜 g) := by
  let c : ℕ → ℝ := fun i ↦ if g i = 0 then 0 else f i / g i
  have heq : ofRealVec 𝕜 f = mulReal c (ofRealVec 𝕜 g) := by
    ext i
    rw [ofRealVec_apply, mulReal_apply, ofRealVec_apply]
    dsimp [c]
    split_ifs with hg
    · have hf0 : f i = 0 := le_antisymm (hg ▸ hfg i) (hf i)
      simp [hf0, hg]
    · rw [← map_mul, div_mul_cancel₀ _ hg]
  rw [heq]
  have hc : ∀ i ∈ (ofRealVec 𝕜 g).support, 0 ≤ c i ∧ c i ≤ 1 := by
    intro i _
    dsimp [c]
    split_ifs with hg
    · exact ⟨le_rfl, zero_le_one⟩
    · have hg_pos : 0 < g i := lt_of_le_of_ne ((hf i).trans (hfg i)) (Ne.symm hg)
      exact ⟨div_nonneg (hf i) hg_pos.le, (div_le_one hg_pos).2 (hfg i)⟩
  have := μ.mulReal_le zero_le_one (ofRealVec 𝕜 g) hc
  rwa [one_mul] at this

/-- Real multiplier contraction (with constant `2` for general signed real multipliers). -/
lemma mulReal_abs_le {c : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (a : ℕ →₀ 𝕜)
    (hc : ∀ i ∈ a.support, |c i| ≤ M) :
    μ (mulReal c a) ≤ 2 * M * μ a := by
  let cpos : ℕ → ℝ := fun i ↦ max (c i) 0
  let cneg : ℕ → ℝ := fun i ↦ max (-c i) 0
  have hdecomp : mulReal c a = mulReal cpos a - mulReal cneg a := by
    ext i
    simp only [sub_apply, mulReal_apply, cpos, cneg]
    rw [← sub_mul, ← map_sub]
    have hsplit : c i = max (c i) 0 - max (-c i) 0 := by
      rcases le_total 0 (c i) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), zero_sub, neg_neg]
    rw [← hsplit]
  have hpos := μ.mulReal_le hM a (fun i hi ↦ ⟨le_max_right _ _,
    max_le ((le_abs_self _).trans (hc i hi)) hM⟩)
  have hneg := μ.mulReal_le hM a (fun i hi ↦ ⟨le_max_right _ _,
    max_le ((neg_le_abs _).trans (hc i hi)) hM⟩)
  rw [hdecomp]
  linarith [μ.sub_le (mulReal cpos a) (mulReal cneg a)]

/-- Finite representability of a spreading norm `μ` in a `𝕜`-normed space `X`. -/
@[expose] def FinRepIn (μ : SpreadingNorm 𝕜) (X : Type*) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Prop :=
  ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ∃ x : Fin n → X, ∀ a : Fin n → 𝕜,
    (1 - ε) * μ (finToFinsupp a) ≤ ‖∑ i : Fin n, a i • x i‖ ∧
    ‖∑ i : Fin n, a i • x i‖ ≤ (1 + ε) * μ (finToFinsupp a)

/-- Exact `ζ`-unconditionality of a spreading norm. -/
@[expose] def IsPhaseUncond (μ : SpreadingNorm 𝕜) (ζ : 𝕜) : Prop :=
  ∀ (s : ℕ → ℕ) (a : ℕ →₀ 𝕜), μ (mulPhase ζ s a) = μ a

/-- Exact `1`-symmetry of a spreading norm under all permutations of `ℕ`. -/
@[expose] def IsSymmetric (μ : SpreadingNorm 𝕜) : Prop :=
  ∀ (σ : Equiv.Perm ℕ) (a : ℕ →₀ 𝕜), μ (a.mapDomain σ) = μ a

/-- If `μ` is finitely representable in `X` and `X` has Rademacher cotype `q` (`1 ≤ q`) with
constant `C`, then any finite family of pairwise disjoint vectors `v : Fin m → (ℕ →₀ 𝕜)` obeys
`(∑ i, μ (v i)^q)^(1/q) ≤ 2 * C * μ (∑ i, v i)`. -/
lemma cotype_disjoint_sum {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hFR : μ.FinRepIn X) {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0}
    (hC : HasCotype X (ENNReal.ofReal q) C) {m : ℕ} (v : Fin m → (ℕ →₀ 𝕜))
    (hdisj : Pairwise fun i j ↦ Disjoint (v i).support (v j).support) :
    (∑ i : Fin m, μ (v i) ^ q) ^ (1 / q) ≤ 2 * (C : ℝ) * μ (∑ i : Fin m, v i) := by
  classical
  have hq_pos : 0 < q := by linarith
  have h1q : Fact (1 ≤ ENNReal.ofReal q) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq⟩
  have htoReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq_pos.le
  let N : ℕ := (univ : Finset (Fin m)).sup (fun i ↦ (v i).support.sup (· + 1))
  have hsupp : ∀ i : Fin m, (v i).support ⊆ range N := by
    intro i k hk
    rw [mem_range]
    have h1 : k + 1 ≤ (v i).support.sup (· + 1) := le_sup (f := (· + 1)) hk
    have h2 : (v i).support.sup (· + 1) ≤ N :=
      le_sup (f := fun j ↦ (v j).support.sup (· + 1)) (mem_univ i)
    omega
  suffices happrox : ∀ δ : ℝ, 0 < δ → δ < 1 →
      (1 - δ) * (∑ i : Fin m, μ (v i) ^ q) ^ (1 / q) ≤
        (1 + δ) * (2 * (C : ℝ) * μ (∑ i : Fin m, v i)) by
    by_contra! hlt
    set L := (∑ i : Fin m, μ (v i) ^ q) ^ (1 / q)
    set R := 2 * (C : ℝ) * μ (∑ i : Fin m, v i)
    have hR_nn : 0 ≤ R := mul_nonneg (mul_nonneg zero_le_two C.coe_nonneg) (μ.nonneg _)
    have hL_pos : 0 < L := lt_of_le_of_lt hR_nn hlt
    set δ := min (1 / 2) ((L - R) / (2 * (L + R)))
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.2 hlt) (by linarith))
    have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hδ_le : δ ≤ (L - R) / (2 * (L + R)) := min_le_right _ _
    have h1 := happrox δ hδ0 hδ1
    have h2 : δ * (L + R) ≤ (L - R) / 2 := by
      have := mul_le_mul_of_nonneg_right hδ_le (show 0 ≤ 2 * (L + R) by linarith)
      rw [div_mul_cancel₀ _ (by linarith)] at this
      linarith
    linarith
  intro δ hδ0 hδ1
  obtain ⟨x, hx⟩ := hFR N hδ0
  let y : Fin m → X := fun i ↦ ∑ k : Fin N, (v i k) • x k
  have hv_eq (i : Fin m) : finToFinsupp (fun k : Fin N ↦ v i k) = v i := by
    ext k
    rw [finToFinsupp_apply]
    split_ifs with hk
    · rfl
    · exact (Finsupp.notMem_support_iff.1 fun hmem ↦ hk (mem_range.1 (hsupp i hmem))).symm
  have hy_lo (i : Fin m) : (1 - δ) * μ (v i) ≤ ‖y i‖ := by
    have := (hx (fun k : Fin N ↦ v i k)).1
    rwa [hv_eq i] at this
  have hy_rad (ε : Fin m → ZMod 2) :
      ‖∑ i : Fin m, rademacherChar 𝕜 (ε i) • y i‖ ≤
        (1 + δ) * (2 * μ (∑ i : Fin m, v i)) := by
    have hsum : ∑ i : Fin m, rademacherChar 𝕜 (ε i) • y i =
        ∑ k : Fin N, (∑ i : Fin m, rademacherChar 𝕜 (ε i) * v i k) • x k := by
      simp only [y, smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_smul]
    rw [hsum]
    have hup := (hx (fun k : Fin N ↦ ∑ i : Fin m, rademacherChar 𝕜 (ε i) * v i k)).2
    have hvec : finToFinsupp (fun k : Fin N ↦ ∑ i : Fin m, rademacherChar 𝕜 (ε i) * v i k) =
        ∑ i : Fin m, rademacherChar 𝕜 (ε i) • v i := by
      ext k
      rw [finToFinsupp_apply, sum_apply]
      split_ifs with hk
      · simp [smul_apply]
      · refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
        rw [smul_apply,
          Finsupp.notMem_support_iff.1 fun hmem ↦ hk (mem_range.1 (hsupp i hmem)), smul_zero]
    rw [hvec] at hup
    refine hup.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
    let Spos : Finset ℕ := (univ.filter (fun i : Fin m ↦ ε i = 0)).biUnion (fun i ↦ (v i).support)
    let Sneg : Finset ℕ := (univ.filter (fun i : Fin m ↦ ε i ≠ 0)).biUnion (fun i ↦ (v i).support)
    have hsplit : ∑ i : Fin m, rademacherChar 𝕜 (ε i) • v i =
        (∑ i : Fin m, v i).filter (· ∈ Spos) - (∑ i : Fin m, v i).filter (· ∈ Sneg) := by
      ext k
      simp only [sum_apply, smul_apply, sub_apply,
        Finsupp.filter_apply, smul_eq_mul]
      by_cases hex : ∃ i : Fin m, k ∈ (v i).support
      · obtain ⟨i₀, hi₀⟩ := hex
        have huniq : ∀ j : Fin m, j ≠ i₀ → v j k = 0 := fun j hj ↦
          Finsupp.notMem_support_iff.1 fun hjk ↦
            Finset.disjoint_left.1 (hdisj hj) hjk hi₀
        have hlhs : ∑ i : Fin m, rademacherChar 𝕜 (ε i) * v i k =
            rademacherChar 𝕜 (ε i₀) * v i₀ k := by
          rw [Finset.sum_eq_single i₀]
          · intro j _ hj; rw [huniq j hj, mul_zero]
          · intro h; exact absurd (mem_univ _) h
        have hsum_v : ∑ i : Fin m, v i k = v i₀ k := by
          rw [Finset.sum_eq_single i₀]
          · intro j _ hj; exact huniq j hj
          · intro h; exact absurd (mem_univ _) h
        rw [hlhs, hsum_v]
        have hnot_other : ∀ {P : Fin m → Prop} [DecidablePred P], ¬P i₀ →
            k ∉ (univ.filter P).biUnion (fun i ↦ (v i).support) := by
          intro P _ hP hmem
          obtain ⟨j, hj, hjk⟩ := mem_biUnion.1 hmem
          have hjP : P j := (mem_filter.1 hj).2
          have hne : j ≠ i₀ := fun heq ↦ hP (heq ▸ hjP)
          exact Finset.disjoint_left.1 (hdisj hne) hjk hi₀
        by_cases hε : ε i₀ = 0
        · have hmemP : k ∈ Spos := mem_biUnion.2 ⟨i₀, mem_filter.2 ⟨mem_univ _, hε⟩, hi₀⟩
          have hnotN : k ∉ Sneg := hnot_other (not_not.2 hε)
          simp [hmemP, hnotN, hε, rademacherChar_apply]
        · have hnotP : k ∉ Spos := hnot_other hε
          have hmemN : k ∈ Sneg := mem_biUnion.2 ⟨i₀, mem_filter.2 ⟨mem_univ _, hε⟩, hi₀⟩
          simp [hnotP, hmemN, hε, rademacherChar_apply]
      · push Not at hex
        have hall0 : ∀ i : Fin m, v i k = 0 := fun i ↦ Finsupp.notMem_support_iff.1 (hex i)
        simp [hall0]
    rw [hsplit]
    calc μ ((∑ i : Fin m, v i).filter (· ∈ Spos) - (∑ i : Fin m, v i).filter (· ∈ Sneg))
        ≤ μ ((∑ i : Fin m, v i).filter (· ∈ Spos)) +
            μ ((∑ i : Fin m, v i).filter (· ∈ Sneg)) := μ.sub_le _ _
      _ ≤ μ (∑ i : Fin m, v i) + μ (∑ i : Fin m, v i) :=
            add_le_add (μ.suppression Spos _) (μ.suppression Sneg _)
      _ = 2 * μ (∑ i : Fin m, v i) := by ring
  have hrad_le : rademacherSecondMoment y ≤ (1 + δ) * (2 * μ (∑ i : Fin m, v i)) := by
    have hnn : 0 ≤ (1 + δ) * (2 * μ (∑ i : Fin m, v i)) := by
      have := μ.nonneg (∑ i : Fin m, v i); positivity
    rw [← steinhausSecondMoment_rademacherChar (𝕜 := 𝕜)]
    have hsq : steinhausSecondMoment (rademacherChar 𝕜) y ^ 2 ≤
        ((1 + δ) * (2 * μ (∑ i : Fin m, v i))) ^ 2 := by
      rw [steinhausSecondMoment_sq]
      calc 𝔼 ε : Fin m → ZMod 2, ‖∑ i : Fin m, rademacherChar 𝕜 (ε i) • y i‖ ^ 2
          ≤ 𝔼 _ε : Fin m → ZMod 2, ((1 + δ) * (2 * μ (∑ i : Fin m, v i))) ^ 2 :=
              expect_le_expect fun ε _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hy_rad ε) 2
        _ = ((1 + δ) * (2 * μ (∑ i : Fin m, v i))) ^ 2 := by
              rw [expect_const]; simp
    nlinarith [steinhausSecondMoment_nonneg (rademacherChar 𝕜) y]
  have hcotype := hasCotype_iff.1 hC m y
  rw [PiLp.norm_eq_sum (by rw [htoReal]; exact hq_pos), htoReal] at hcotype
  have hlo : (1 - δ) * (∑ i : Fin m, μ (v i) ^ q) ^ (1 / q) ≤
      (∑ i : Fin m, ‖y i‖ ^ q) ^ (1 / q) := by
    have h1d : 0 ≤ 1 - δ := sub_nonneg.2 hδ1.le
    calc (1 - δ) * (∑ i : Fin m, μ (v i) ^ q) ^ (1 / q)
        = ((1 - δ) ^ q) ^ (1 / q) * (∑ i : Fin m, μ (v i) ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul h1d, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      _ = ((1 - δ) ^ q * ∑ i : Fin m, μ (v i) ^ q) ^ (1 / q) := by
            rw [← Real.mul_rpow (Real.rpow_nonneg h1d q)
              (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (μ.nonneg _) q)]
      _ = (∑ i : Fin m, ((1 - δ) * μ (v i)) ^ q) ^ (1 / q) := by
            congr 1; rw [mul_sum]
            exact sum_congr rfl fun i _ ↦ (Real.mul_rpow h1d (μ.nonneg _)).symm
      _ ≤ (∑ i : Fin m, ‖y i‖ ^ q) ^ (1 / q) :=
            Real.rpow_le_rpow
              (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (mul_nonneg h1d (μ.nonneg _)) q)
              (sum_le_sum fun i _ ↦
                Real.rpow_le_rpow (mul_nonneg h1d (μ.nonneg _)) (hy_lo i) hq_pos.le)
              (by positivity)
  calc (1 - δ) * (∑ i : Fin m, μ (v i) ^ q) ^ (1 / q)
      ≤ (∑ i : Fin m, ‖y i‖ ^ q) ^ (1 / q) := hlo
    _ ≤ (C : ℝ) * rademacherSecondMoment y := hcotype
    _ ≤ (C : ℝ) * ((1 + δ) * (2 * μ (∑ i : Fin m, v i))) :=
          mul_le_mul_of_nonneg_left hrad_le C.coe_nonneg
    _ = (1 + δ) * (2 * (C : ℝ) * μ (∑ i : Fin m, v i)) := by ring

/-- Lower bound `μ (constBlock L) ≥ (2 * C)⁻¹ * L ^ (1 / q)` from cotype `q`. -/
lemma constBlock_ge_of_cotype {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (hFR : μ.FinRepIn X) {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0}
    (hC : HasCotype X (ENNReal.ofReal q) C) (L : ℕ) :
    (L : ℝ) ^ (1 / q) ≤ 2 * (C : ℝ) * μ (constBlock 𝕜 L) := by
  have h := μ.cotype_disjoint_sum hFR hq hC (fun i : Fin L ↦ Finsupp.single (i : ℕ) (1 : 𝕜))
    (fun i j hij ↦ by
      dsimp only
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finsupp.mem_support_iff, Finsupp.single_apply, ne_eq] at hk1 hk2
      by_cases hi : k = (i : ℕ)
      · by_cases hj : k = (j : ℕ)
        · exact hij (Fin.ext (hi.symm.trans hj))
        · simp [hj] at hk2
      · simp [hi] at hk1)
  have hlhs : ∑ i : Fin L, μ (Finsupp.single (i : ℕ) (1 : 𝕜)) ^ q = (L : ℝ) := by
    simp [μ.single_one_at]
  have hrhs : ∑ i : Fin L, Finsupp.single (i : ℕ) (1 : 𝕜) = constBlock 𝕜 L := by
    ext k
    simp only [constBlock, indicatorVec_apply, sum_apply, Finsupp.single_apply,
      mem_range]
    split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro b _ hb; simp [Fin.ext_iff.not.1 hb.symm]
      · intro h; exact absurd (mem_univ _) h
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [show k ≠ (b : ℕ) by omega]
  rw [hlhs, hrhs] at h
  exact h

end SpreadingNorm

end SpreadingNormDef

/-! ### Section 3: Contiguous and interleaved block embeddings -/

section Blocks

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma mul_add_div_eq {M i r : ℕ} (hM : 0 < M) (hr : r < M) :
    (i * M + r) / M = i := by
  rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hr, add_zero]

private lemma mul_add_mod_eq {M i r : ℕ} (hr : r < M) :
    (i * M + r) % M = r := by
  rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]

lemma strictMono_div_mod {M₁ M₂ : ℕ} {f g : ℕ → ℕ} (hM₁ : 0 < M₁)
    (hf : StrictMono f) (hg : StrictMono g) (hg_lt : ∀ r < M₁, g r < M₂) :
    StrictMono (fun k ↦ f (k / M₁) * M₂ + g (k % M₁)) := by
  intro k₁ k₂ hlt
  dsimp only
  have hq : k₁ / M₁ ≤ k₂ / M₁ := Nat.div_le_div_right hlt.le
  rcases eq_or_lt_of_le hq with heq | hqlt
  · rw [heq]
    have hr : k₁ % M₁ < k₂ % M₁ := by
      have h1 : k₁ = (k₁ / M₁) * M₁ + k₁ % M₁ := by rw [mul_comm, Nat.div_add_mod]
      have h2 : k₂ = (k₂ / M₁) * M₁ + k₂ % M₁ := by rw [mul_comm, Nat.div_add_mod]
      nlinarith
    exact Nat.add_lt_add_left (hg hr) _
  · have hflt : f (k₁ / M₁) + 1 ≤ f (k₂ / M₁) := hf hqlt
    have hmul : (f (k₁ / M₁) + 1) * M₂ ≤ f (k₂ / M₁) * M₂ := Nat.mul_le_mul_right M₂ hflt
    have hr1 : g (k₁ % M₁) < M₂ := hg_lt _ (Nat.mod_lt k₁ hM₁)
    nlinarith

/-- Contiguous block embedding: for `u` supported in `range M` (`M > 0`), places a copy of `u`
in slot `[i * M, (i + 1) * M)` weighted by `a i`. Swapping `u` and `a` gives interleaved blocks. -/
def contigBlock (M : ℕ) (u a : ℕ →₀ 𝕜) : ℕ →₀ 𝕜 :=
  ∑ i ∈ a.support, ∑ r ∈ u.support, (a i * u r) • Finsupp.single (i * M + r) (1 : 𝕜)

lemma contigBlock_apply {M : ℕ} {u : ℕ →₀ 𝕜} (hu : u.support ⊆ range M) (hM : 0 < M)
    (a : ℕ →₀ 𝕜) (k : ℕ) :
    contigBlock M u a k = a (k / M) * u (k % M) := by
  simp only [contigBlock, sum_apply, smul_apply, Finsupp.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hdiv : k / M ∈ a.support
  · rw [Finset.sum_eq_single (k / M)]
    · by_cases hmod : k % M ∈ u.support
      · rw [Finset.sum_eq_single (k % M)]
        · simp [mul_comm, Nat.div_add_mod]
        · intro r hr hne
          have hne' : k ≠ k / M * M + r := fun heq ↦ by
            have hm : k % M = r := by rw [heq]; exact mul_add_mod_eq (mem_range.1 (hu hr))
            exact hne hm.symm
          simp [hne']
        · intro h; exact absurd hmod h
      · rw [Finsupp.notMem_support_iff.1 hmod, mul_zero]
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hne' : k ≠ k / M * M + r := fun heq ↦ by
          have hm : k % M = r := by rw [heq]; exact mul_add_mod_eq (mem_range.1 (hu hr))
          exact hmod (hm ▸ hr)
        simp [hne']
    · intro i _ hne
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hne' : k ≠ i * M + r := fun heq ↦ by
        have hd : k / M = i := by rw [heq]; exact mul_add_div_eq hM (mem_range.1 (hu hr))
        exact hne hd.symm
      simp [hne']
    · intro h; exact absurd hdiv h
  · rw [Finsupp.notMem_support_iff.1 hdiv, zero_mul]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun r hr ↦ ?_
    have hne' : k ≠ i * M + r := fun heq ↦ by
      have hd : k / M = i := by rw [heq]; exact mul_add_div_eq hM (mem_range.1 (hu hr))
      exact hdiv (hd ▸ hi)
    simp [hne']

lemma contigBlock_support_subset {M N : ℕ} {u a : ℕ →₀ 𝕜} (hu : u.support ⊆ range M)
    (ha : a.support ⊆ range N) (hM : 0 < M) :
    (contigBlock M u a).support ⊆ range (N * M) := by
  intro k hk
  rw [Finsupp.mem_support_iff, contigBlock_apply hu hM] at hk
  have ha_ne : a (k / M) ≠ 0 := fun h0 ↦ hk (by simp [h0])
  have hlt : k / M < N := mem_range.1 (ha (Finsupp.mem_support_iff.2 ha_ne))
  rw [mem_range]
  have hmod : k % M < M := Nat.mod_lt k hM
  have hdm : k = (k / M) * M + k % M := by rw [mul_comm, Nat.div_add_mod]
  have hle : (k / M + 1) * M ≤ N * M := Nat.mul_le_mul_right M hlt
  nlinarith

lemma contigBlock_zero_right {M : ℕ} {u : ℕ →₀ 𝕜} (hu : u.support ⊆ range M) (hM : 0 < M) :
    contigBlock M u 0 = 0 := by
  ext k; simp [contigBlock_apply hu hM]

lemma contigBlock_add_right {M : ℕ} {u : ℕ →₀ 𝕜} (hu : u.support ⊆ range M) (hM : 0 < M)
    (a b : ℕ →₀ 𝕜) :
    contigBlock M u (a + b) = contigBlock M u a + contigBlock M u b := by
  ext k; simp [contigBlock_apply hu hM, add_mul]

lemma contigBlock_smul_right {M : ℕ} {u : ℕ →₀ 𝕜} (hu : u.support ⊆ range M) (hM : 0 < M)
    (c : 𝕜) (a : ℕ →₀ 𝕜) :
    contigBlock M u (c • a) = c • contigBlock M u a := by
  ext k; simp [contigBlock_apply hu hM, mul_assoc]

lemma contigBlock_single_zero_right {M : ℕ} {u : ℕ →₀ 𝕜} (hu : u.support ⊆ range M) (hM : 0 < M) :
    contigBlock M u (Finsupp.single 0 (1 : 𝕜)) = u := by
  ext k
  rw [contigBlock_apply hu hM, Finsupp.single_apply]
  split_ifs with h0
  · have hkM : k < M := by
      by_contra! hge
      have hpos : 0 < k / M := Nat.div_pos hge hM
      omega
    rw [one_mul, Nat.mod_eq_of_lt hkM]
  · rw [zero_mul]
    symm
    exact Finsupp.notMem_support_iff.1 fun hmem ↦
      h0 (Nat.div_eq_of_lt (mem_range.1 (hu hmem)))

lemma contigBlock_add_left {n : ℕ} {a b : ℕ →₀ 𝕜} (ha : a.support ⊆ range n)
    (hb : b.support ⊆ range n) (hn : 0 < n) (u : ℕ →₀ 𝕜) :
    contigBlock n (a + b) u = contigBlock n a u + contigBlock n b u := by
  have hab : (a + b).support ⊆ range n := (Finsupp.support_add).trans (union_subset ha hb)
  ext k; simp [contigBlock_apply hab hn, contigBlock_apply ha hn, contigBlock_apply hb hn, mul_add]

lemma contigBlock_smul_left {n : ℕ} {a : ℕ →₀ 𝕜} (ha : a.support ⊆ range n) (hn : 0 < n)
    (c : 𝕜) (u : ℕ →₀ 𝕜) :
    contigBlock n (c • a) u = c • contigBlock n a u := by
  have hca : (c • a).support ⊆ range n := Finsupp.support_smul.trans ha
  ext k
  simp only [contigBlock_apply hca hn, contigBlock_apply ha hn, smul_apply, smul_eq_mul]
  ring

/-- Stretch every coordinate of `u` into a constant block of length `m`. -/
def stretchBlock (m : ℕ) (u : ℕ →₀ 𝕜) : ℕ →₀ 𝕜 :=
  contigBlock m (constBlock 𝕜 m) u

/-- Repeat `a` (supported in `range n`) `m` times consecutively. -/
def repBlock (m n : ℕ) (a : ℕ →₀ 𝕜) : ℕ →₀ 𝕜 :=
  contigBlock n a (constBlock 𝕜 m)

lemma stretchBlock_apply {m : ℕ} (hm : 0 < m) (u : ℕ →₀ 𝕜) (k : ℕ) :
    stretchBlock m u k = u (k / m) := by
  have hsupp : (constBlock 𝕜 m).support ⊆ range m := by rw [constBlock, indicatorVec_support]
  rw [stretchBlock, contigBlock_apply hsupp hm, constBlock, indicatorVec_apply]
  simp [Nat.mod_lt k hm]

lemma repBlock_apply {m n : ℕ} {a : ℕ →₀ 𝕜} (ha : a.support ⊆ range n) (hn : 0 < n) (k : ℕ) :
    repBlock m n a k = if k / n < m then a (k % n) else 0 := by
  rw [repBlock, contigBlock_apply ha hn, constBlock, indicatorVec_apply]
  simp

lemma repBlock_support_subset {m n : ℕ} {a : ℕ →₀ 𝕜} (ha : a.support ⊆ range n) (hn : 0 < n) :
    (repBlock m n a).support ⊆ range (m * n) := by
  have hcm : (constBlock 𝕜 m).support ⊆ range m := by rw [constBlock, indicatorVec_support]
  exact contigBlock_support_subset ha hcm hn

/-- Exact associativity between `repBlock` and `stretchBlock` under interleaved `contigBlock`. -/
lemma contigBlock_repBlock_eq_stretchBlock {m n : ℕ} {a : ℕ →₀ 𝕜}
    (ha : a.support ⊆ range n) (hm : 0 < m) (hn : 0 < n) (u : ℕ →₀ 𝕜) :
    contigBlock (m * n) (repBlock m n a) u = contigBlock n a (stretchBlock m u) := by
  have hrep_supp : (repBlock m n a).support ⊆ range (m * n) := repBlock_support_subset ha hn
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  ext k
  rw [contigBlock_apply hrep_supp hmn, repBlock_apply ha hn, contigBlock_apply ha hn,
    stretchBlock_apply hm]
  have hlt : (k % (m * n)) / n < m := (Nat.div_lt_iff_lt_mul hn).2 (Nat.mod_lt k hmn)
  have hdiv : k / (m * n) = (k / n) / m := by rw [mul_comm, Nat.div_div_eq_div_mul]
  have hmod : (k % (m * n)) % n = k % n := Nat.mod_mul_left_mod k m n
  simp [hlt, hdiv, hmod]

/-- Spreading invariance of `contigBlock` in its right argument. -/
lemma SpreadingNorm.contigBlock_mapDomain_right (μ : SpreadingNorm 𝕜) {M : ℕ} {u : ℕ →₀ 𝕜}
    (hu : u.support ⊆ range M) (hM : 0 < M) {φ : ℕ → ℕ} (hφ : StrictMono φ) (a : ℕ →₀ 𝕜) :
    μ (contigBlock M u (a.mapDomain φ)) = μ (contigBlock M u a) := by
  let ψ : ℕ → ℕ := fun k ↦ φ (k / M) * M + k % M
  have hψ : StrictMono ψ := strictMono_div_mod hM hφ strictMono_id fun _ hr ↦ hr
  have hmap : (contigBlock M u a).mapDomain ψ = contigBlock M u (a.mapDomain φ) := by
    ext k
    rw [contigBlock_apply hu hM]
    by_cases hmem : ∃ i, φ i = k / M
    · obtain ⟨i, hi⟩ := hmem
      have hr : k % M < M := Nat.mod_lt k hM
      have h1 : (i * M + k % M) / M = i := mul_add_div_eq hM hr
      have h2 : (i * M + k % M) % M = k % M := mul_add_mod_eq hr
      have hk_eq : ψ (i * M + k % M) = k := by
        dsimp [ψ]; rw [h1, h2, hi, mul_comm, Nat.div_add_mod]
      rw [← hk_eq, Finsupp.mapDomain_apply_of_injective hψ.injective, contigBlock_apply hu hM,
        h1, h2, hk_eq, ← hi, Finsupp.mapDomain_apply_of_injective hφ.injective]
    · have hnotψ : k ∉ Set.range ψ := by
        rintro ⟨j, hj⟩
        have hdiv : ψ j / M = φ (j / M) := mul_add_div_eq hM (Nat.mod_lt j hM)
        exact hmem ⟨j / M, by rw [← hdiv, hj]⟩
      have hnotφ : k / M ∉ Set.range φ := by rintro ⟨i, hi⟩; exact hmem ⟨i, hi⟩
      rw [Finsupp.mapDomain_of_notMem_range _ _ hnotψ, Finsupp.mapDomain_of_notMem_range _ _ hnotφ,
        zero_mul]
  rw [← hmap, μ.spreading hψ]

/-- Suppression `1`-unconditionality of `contigBlock` in its right argument. -/
lemma SpreadingNorm.contigBlock_filter_right (μ : SpreadingNorm 𝕜) {M : ℕ} {u : ℕ →₀ 𝕜}
    (hu : u.support ⊆ range M) (hM : 0 < M) (S : Finset ℕ) (a : ℕ →₀ 𝕜) :
    μ (contigBlock M u (a.filter (· ∈ S))) ≤ μ (contigBlock M u a) := by
  let T : Finset ℕ := (contigBlock M u a).support.filter (fun k ↦ k / M ∈ S)
  have hfilt : (contigBlock M u a).filter (· ∈ T) = contigBlock M u (a.filter (· ∈ S)) := by
    ext k
    simp only [Finsupp.filter_apply, contigBlock_apply hu hM, mem_filter,
      Finsupp.mem_support_iff, T]
    by_cases hS : k / M ∈ S
    · by_cases hnz : a (k / M) * u (k % M) ≠ 0
      · simp [hS, hnz]
      · push Not at hnz; simp [hS, hnz]
    · simp [hS]
  rw [← hfilt]
  exact μ.suppression T _

/-- Contiguous block spreading norm `a ↦ μ (contigBlock M u a) / μ u`. -/
def SpreadingNorm.contigNorm (μ : SpreadingNorm 𝕜) {M : ℕ} (u : ℕ →₀ 𝕜)
    (hu : u.support ⊆ range M) (hM : 0 < M) (hu0 : 0 < μ u) : SpreadingNorm 𝕜 where
  toFun a := μ (contigBlock M u a) / μ u
  nonneg' a := div_nonneg (μ.nonneg _) hu0.le
  zero' := by rw [contigBlock_zero_right hu hM, μ.map_zero, zero_div]
  triangle' a b := by
    rw [contigBlock_add_right hu hM, ← add_div]
    exact div_le_div_of_nonneg_right (μ.triangle _ _) hu0.le
  smul' c a := by rw [contigBlock_smul_right hu hM, μ.smul, mul_div_assoc]
  single_one' := by rw [contigBlock_single_zero_right hu hM, div_self hu0.ne']
  spreading' φ hφ a := by rw [μ.contigBlock_mapDomain_right hu hM hφ]
  suppression' S a := div_le_div_of_nonneg_right (μ.contigBlock_filter_right hu hM S a) hu0.le

lemma SpreadingNorm.contigNorm_apply (μ : SpreadingNorm 𝕜) {M : ℕ} (u : ℕ →₀ 𝕜)
    (hu : u.support ⊆ range M) (hM : 0 < M) (hu0 : 0 < μ u) (a : ℕ →₀ 𝕜) :
    μ.contigNorm u hu hM hu0 a = μ (contigBlock M u a) / μ u := by rfl

lemma SpreadingNorm.contigNorm_finRepIn (μ : SpreadingNorm 𝕜) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hFR : μ.FinRepIn X)
    {M : ℕ} (u : ℕ →₀ 𝕜) (hu : u.support ⊆ range M) (hM : 0 < M) (hu0 : 0 < μ u) :
    (μ.contigNorm u hu hM hu0).FinRepIn X := by
  intro n ε hε
  obtain ⟨x, hx⟩ := hFR (n * M) hε
  let y : Fin n → X := fun i ↦
    (((μ u)⁻¹ : ℝ) : 𝕜) • ∑ r : Fin M, u r • x ⟨i.val * M + r.val, by
      have hmul : (i.val + 1) * M ≤ n * M := Nat.mul_le_mul_right M i.isLt
      nlinarith [r.isLt]⟩
  refine ⟨y, fun a ↦ ?_⟩
  have hdiv_lt : ∀ k : Fin (n * M), k.val / M < n := fun k ↦
    Nat.div_lt_of_lt_mul (by linarith [k.isLt, mul_comm n M])
  let b : Fin (n * M) → 𝕜 := fun k ↦
    ((μ u)⁻¹ : ℝ) * (a ⟨k.val / M, hdiv_lt k⟩ * u (k.val % M))
  have hsum_eq : ∑ i : Fin n, a i • y i = ∑ k : Fin (n * M), b k • x k := by
    simp only [y, smul_sum, smul_smul]
    let e : Fin n × Fin M ≃ Fin (n * M) :=
      { toFun := fun p ↦ ⟨p.1.val * M + p.2.val, by
          have hmul : (p.1.val + 1) * M ≤ n * M := Nat.mul_le_mul_right M p.1.isLt
          nlinarith [p.2.isLt]⟩
        invFun := fun k ↦ (⟨k.val / M, hdiv_lt k⟩, ⟨k.val % M, Nat.mod_lt k.val hM⟩)
        left_inv := fun ⟨i, r⟩ ↦ Prod.ext
          (Fin.ext (mul_add_div_eq hM r.isLt)) (Fin.ext (mul_add_mod_eq r.isLt))
        right_inv := fun k ↦ Fin.ext (by dsimp; rw [mul_comm, Nat.div_add_mod]) }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun ⟨i, r⟩ ↦ ?_
    dsimp [e, b]
    have h1 := mul_add_div_eq (i := i.val) hM r.isLt
    have h2 := mul_add_mod_eq (i := i.val) r.isLt
    congr 1; simp only [h1, h2]; ring
  have hvec : finToFinsupp b = (((μ u)⁻¹ : ℝ) : 𝕜) • contigBlock M u (finToFinsupp a) := by
    ext k
    rw [finToFinsupp_apply, smul_apply, contigBlock_apply hu hM, finToFinsupp_apply,
      smul_eq_mul]
    by_cases hk : k < n * M
    · have hdk : k / M < n := Nat.div_lt_of_lt_mul (by linarith [mul_comm n M])
      simp [hk, hdk, b]
    · have hdk : ¬k / M < n := fun hlt ↦ hk (by
        have hle : (k / M + 1) * M ≤ n * M := Nat.mul_le_mul_right M hlt
        have hdm : k = (k / M) * M + k % M := by rw [mul_comm, Nat.div_add_mod]
        have hr : k % M < M := Nat.mod_lt k hM
        nlinarith)
      simp [hk, hdk]
  have hnorm_b : μ (finToFinsupp b) = μ.contigNorm u hu hM hu0 (finToFinsupp a) := by
    rw [hvec, μ.smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hu0)]
    change (μ u)⁻¹ * μ (contigBlock M u (finToFinsupp a)) =
      μ (contigBlock M u (finToFinsupp a)) / μ u
    ring
  rw [hsum_eq, ← hnorm_b]
  exact hx b

/-- Independence of `μ (contigBlock n a u)` from the slot width `n` (for `a.support ⊆ range n`). -/
lemma SpreadingNorm.contigBlock_width_indep (μ : SpreadingNorm 𝕜) {n₁ n₂ : ℕ} {a : ℕ →₀ 𝕜}
    (ha₁ : a.support ⊆ range n₁) (ha₂ : a.support ⊆ range n₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (u : ℕ →₀ 𝕜) :
    μ (contigBlock n₁ a u) = μ (contigBlock n₂ a u) := by
  suffices hle : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → 0 < m₁ → a.support ⊆ range m₁ →
      μ (contigBlock m₁ a u) = μ (contigBlock m₂ a u) by
    exact (hle (le_max_left n₁ n₂) hn₁ ha₁).trans (hle (le_max_right n₁ n₂) hn₂ ha₂).symm
  intro m₁ m₂ hm hm₁ ha
  have hm₂ : 0 < m₂ := lt_of_lt_of_le hm₁ hm
  have ha' : a.support ⊆ range m₂ := ha.trans (range_mono hm)
  let ψ : ℕ → ℕ := fun k ↦ (k / m₁) * m₂ + k % m₁
  have hψ : StrictMono ψ := strictMono_div_mod hm₁ strictMono_id strictMono_id
    fun _ hr ↦ hr.trans_le hm
  have hmap : (contigBlock m₁ a u).mapDomain ψ = contigBlock m₂ a u := by
    ext k
    rw [contigBlock_apply ha' hm₂]
    by_cases hr : k % m₂ < m₁
    · have h1 := mul_add_div_eq (i := k / m₂) hm₁ hr
      have h2 := mul_add_mod_eq (i := k / m₂) hr
      have hk_eq : ψ ((k / m₂) * m₁ + k % m₂) = k := by
        dsimp [ψ]; rw [h1, h2, mul_comm, Nat.div_add_mod]
      rw [← hk_eq, Finsupp.mapDomain_apply_of_injective hψ.injective, contigBlock_apply ha hm₁,
        h1, h2, hk_eq]
    · have hnotψ : k ∉ Set.range ψ := by
        rintro ⟨j, hj⟩
        have hmod : ψ j % m₂ = j % m₁ := mul_add_mod_eq ((Nat.mod_lt j hm₁).trans_le hm)
        exact hr (by rw [← hj, hmod]; exact Nat.mod_lt j hm₁)
      rw [Finsupp.mapDomain_of_notMem_range _ _ hnotψ]
      have ha0 : a (k % m₂) = 0 :=
        Finsupp.notMem_support_iff.1 fun hmem ↦ hr (mem_range.1 (ha hmem))
      rw [ha0, mul_zero]
  rw [← hmap, μ.spreading hψ]

/-- Width parameter `suppWidth a = a.support.sup (· + 1) + 1`, positive with `support ⊆ range`. -/
def suppWidth (a : ℕ →₀ 𝕜) : ℕ := a.support.sup (· + 1) + 1

lemma suppWidth_pos (a : ℕ →₀ 𝕜) : 0 < suppWidth a := Nat.succ_pos _

lemma support_subset_range_suppWidth (a : ℕ →₀ 𝕜) : a.support ⊆ range (suppWidth a) := by
  intro k hk
  rw [mem_range]
  have hle : k + 1 ≤ a.support.sup (· + 1) := le_sup (f := (· + 1)) hk
  dsimp [suppWidth]; omega

/-- Interleaved block spreading norm `a ↦ μ (contigBlock (suppWidth a) a u) / μ u`. -/
def SpreadingNorm.interleaveNorm (μ : SpreadingNorm 𝕜) (u : ℕ →₀ 𝕜) (hu0 : 0 < μ u) :
    SpreadingNorm 𝕜 where
  toFun a := μ (contigBlock (suppWidth a) a u) / μ u
  nonneg' a := div_nonneg (μ.nonneg _) hu0.le
  zero' := by
    have h0 : contigBlock (suppWidth (0 : ℕ →₀ 𝕜)) 0 u = 0 := by
      ext k; simp [contigBlock_apply (support_subset_range_suppWidth 0) (suppWidth_pos 0)]
    rw [h0, μ.map_zero, zero_div]
  triangle' a b := by
    let n := max (suppWidth a) (max (suppWidth b) (suppWidth (a + b)))
    have hn : 0 < n := lt_of_lt_of_le (suppWidth_pos a) (le_max_left _ _)
    have ha : a.support ⊆ range n :=
      (support_subset_range_suppWidth a).trans (range_mono (le_max_left _ _))
    have hb : b.support ⊆ range n :=
      (support_subset_range_suppWidth b).trans
        (range_mono ((le_max_left _ _).trans (le_max_right _ _)))
    have hab : (a + b).support ⊆ range n :=
      (support_subset_range_suppWidth (a + b)).trans
        (range_mono ((le_max_right _ _).trans (le_max_right _ _)))
    rw [μ.contigBlock_width_indep (support_subset_range_suppWidth (a + b)) hab (suppWidth_pos _) hn,
      μ.contigBlock_width_indep (support_subset_range_suppWidth a) ha (suppWidth_pos _) hn,
      μ.contigBlock_width_indep (support_subset_range_suppWidth b) hb (suppWidth_pos _) hn,
      contigBlock_add_left ha hb hn, ← add_div]
    exact div_le_div_of_nonneg_right (μ.triangle _ _) hu0.le
  smul' c a := by
    let n := max (suppWidth a) (suppWidth (c • a))
    have hn : 0 < n := lt_of_lt_of_le (suppWidth_pos a) (le_max_left _ _)
    have ha : a.support ⊆ range n :=
      (support_subset_range_suppWidth a).trans (range_mono (le_max_left _ _))
    have hca : (c • a).support ⊆ range n :=
      (support_subset_range_suppWidth (c • a)).trans (range_mono (le_max_right _ _))
    rw [μ.contigBlock_width_indep (support_subset_range_suppWidth (c • a)) hca (suppWidth_pos _) hn,
      μ.contigBlock_width_indep (support_subset_range_suppWidth a) ha (suppWidth_pos _) hn,
      contigBlock_smul_left ha hn, μ.smul, mul_div_assoc]
  single_one' := by
    have hs1 : (Finsupp.single 0 (1 : 𝕜)).support ⊆ range 1 := by simp
    rw [μ.contigBlock_width_indep (support_subset_range_suppWidth _) hs1 (suppWidth_pos _) one_pos]
    have heq : contigBlock 1 (Finsupp.single 0 (1 : 𝕜)) u = u := by
      ext k; simp [contigBlock_apply hs1 one_pos, Nat.mod_one]
    rw [heq, div_self hu0.ne']
  spreading' φ hφ a := by
    let n₀ := suppWidth a
    let n₁ := max (suppWidth (a.mapDomain φ)) (φ n₀ + 1)
    have hn₀ : 0 < n₀ := suppWidth_pos a
    have hn₁ : 0 < n₁ := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
    have ha₀ : a.support ⊆ range n₀ := support_subset_range_suppWidth a
    have hφ_lt : ∀ i < n₀, φ i < n₁ := fun i hi ↦
      (hφ hi).trans_le ((Nat.le_succ _).trans (le_max_right _ _))
    have hmap_supp : (a.mapDomain φ).support ⊆ range n₁ :=
      (support_subset_range_suppWidth _).trans (range_mono (le_max_left _ _))
    rw [μ.contigBlock_width_indep (support_subset_range_suppWidth _) hmap_supp
      (suppWidth_pos _) hn₁]
    let ψ : ℕ → ℕ := fun k ↦ (k / n₀) * n₁ + φ (k % n₀)
    have hψ : StrictMono ψ := strictMono_div_mod hn₀ strictMono_id hφ hφ_lt
    have hmap : (contigBlock n₀ a u).mapDomain ψ = contigBlock n₁ (a.mapDomain φ) u := by
      ext k
      rw [contigBlock_apply hmap_supp hn₁]
      by_cases hmem : ∃ i < n₀, φ i = k % n₁
      · obtain ⟨i, hi, hφi⟩ := hmem
        have h1 := mul_add_div_eq (i := k / n₁) hn₀ hi
        have h2 := mul_add_mod_eq (i := k / n₁) hi
        have hk_eq : ψ ((k / n₁) * n₀ + i) = k := by
          dsimp [ψ]; rw [h1, h2, hφi, mul_comm, Nat.div_add_mod]
        rw [← hk_eq, Finsupp.mapDomain_apply_of_injective hψ.injective, contigBlock_apply ha₀ hn₀,
          h1, h2, hk_eq, ← hφi, Finsupp.mapDomain_apply_of_injective hφ.injective]
      · have hnotψ : k ∉ Set.range ψ := by
          rintro ⟨j, hj⟩
          have hmod : ψ j % n₁ = φ (j % n₀) :=
            mul_add_mod_eq (hφ_lt _ (Nat.mod_lt j hn₀))
          exact hmem ⟨j % n₀, Nat.mod_lt j hn₀, by rw [← hmod, hj]⟩
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnotψ]
        by_cases hrange : k % n₁ ∈ Set.range φ
        · obtain ⟨i, hi⟩ := hrange
          rw [← hi, Finsupp.mapDomain_apply_of_injective hφ.injective]
          have hi_ge : ¬i < n₀ := fun hlt ↦ hmem ⟨i, hlt, hi⟩
          have ha0 : a i = 0 :=
            Finsupp.notMem_support_iff.1 fun hm ↦ hi_ge (mem_range.1 (ha₀ hm))
          rw [ha0, mul_zero]
        · rw [Finsupp.mapDomain_of_notMem_range _ _ hrange, mul_zero]
    rw [← hmap, μ.spreading hψ]
  suppression' S a := by
    let n := suppWidth a
    have hn : 0 < n := suppWidth_pos a
    have ha : a.support ⊆ range n := support_subset_range_suppWidth a
    have hf : (a.filter (· ∈ S)).support ⊆ range n := by
      rw [Finsupp.support_filter]; exact (filter_subset _ _).trans ha
    rw [μ.contigBlock_width_indep (support_subset_range_suppWidth _) hf (suppWidth_pos _) hn]
    let T : Finset ℕ := (contigBlock n a u).support.filter (fun k ↦ k % n ∈ S)
    have hfilt : (contigBlock n a u).filter (· ∈ T) = contigBlock n (a.filter (· ∈ S)) u := by
      ext k
      simp only [Finsupp.filter_apply, contigBlock_apply ha hn, contigBlock_apply hf hn,
        mem_filter, Finsupp.mem_support_iff, T]
      by_cases hS : k % n ∈ S
      · by_cases hnz : u (k / n) * a (k % n) ≠ 0
        · simp [hS, hnz]
        · push Not at hnz; simp [hS, hnz]
      · simp [hS]
    rw [← hfilt]
    exact div_le_div_of_nonneg_right (μ.suppression T _) hu0.le

lemma SpreadingNorm.interleaveNorm_apply (μ : SpreadingNorm 𝕜) (u : ℕ →₀ 𝕜) (hu0 : 0 < μ u)
    {n : ℕ} {a : ℕ →₀ 𝕜} (ha : a.support ⊆ range n) (hn : 0 < n) :
    μ.interleaveNorm u hu0 a = μ (contigBlock n a u) / μ u := by
  change μ (contigBlock (suppWidth a) a u) / μ u = μ (contigBlock n a u) / μ u
  rw [μ.contigBlock_width_indep (support_subset_range_suppWidth a) ha (suppWidth_pos a) hn]

lemma SpreadingNorm.interleaveNorm_isPhaseUncond (μ : SpreadingNorm 𝕜) {ζ : 𝕜}
    (hζ : μ.IsPhaseUncond ζ) (u : ℕ →₀ 𝕜) (hu0 : 0 < μ u) :
    (μ.interleaveNorm u hu0).IsPhaseUncond ζ := by
  intro s a
  let n := suppWidth a
  have hn : 0 < n := suppWidth_pos a
  have ha : a.support ⊆ range n := support_subset_range_suppWidth a
  have hma : (mulPhase ζ s a).support ⊆ range n := fun k hk ↦ by
    rw [Finsupp.mem_support_iff, mulPhase_apply] at hk
    exact ha (Finsupp.mem_support_iff.2 fun h0 ↦ hk (by simp [h0]))
  rw [μ.interleaveNorm_apply u hu0 hma hn, μ.interleaveNorm_apply u hu0 ha hn]
  have heq : contigBlock n (mulPhase ζ s a) u =
      mulPhase ζ (fun k ↦ s (k % n)) (contigBlock n a u) := by
    ext k
    simp only [contigBlock_apply hma hn, contigBlock_apply ha hn, mulPhase_apply]
    ring
  rw [heq, hζ]

lemma SpreadingNorm.interleaveNorm_finRepIn (μ : SpreadingNorm 𝕜) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hFR : μ.FinRepIn X)
    (u : ℕ →₀ 𝕜) (hu0 : 0 < μ u) :
    (μ.interleaveNorm u hu0).FinRepIn X := by
  intro n ε hε
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Fin.elim0, fun a ↦ by
      have ha : finToFinsupp a = 0 := by ext k; simp [finToFinsupp_apply]
      simp [ha, SpreadingNorm.map_zero]⟩
  let M := suppWidth u
  have hu : u.support ⊆ range M := support_subset_range_suppWidth u
  obtain ⟨x, hx⟩ := hFR (M * n) hε
  have hdiv_lt : ∀ k : Fin (M * n), k.val / n < M := fun k ↦
    Nat.div_lt_of_lt_mul (by linarith [k.isLt, mul_comm M n])
  let y : Fin n → X := fun i ↦
    (((μ u)⁻¹ : ℝ) : 𝕜) • ∑ r : Fin M, u r • x ⟨r.val * n + i.val, by
      have hmul : (r.val + 1) * n ≤ M * n := Nat.mul_le_mul_right n r.isLt
      nlinarith [i.isLt]⟩
  refine ⟨y, fun a ↦ ?_⟩
  let b : Fin (M * n) → 𝕜 := fun k ↦
    ((μ u)⁻¹ : ℝ) * (u (k.val / n) * a ⟨k.val % n, Nat.mod_lt k.val hn⟩)
  have hsum_eq : ∑ i : Fin n, a i • y i = ∑ k : Fin (M * n), b k • x k := by
    simp only [y, smul_sum, smul_smul]
    let e : Fin n × Fin M ≃ Fin (M * n) :=
      { toFun := fun p ↦ ⟨p.2.val * n + p.1.val, by
          have hmul : (p.2.val + 1) * n ≤ M * n := Nat.mul_le_mul_right n p.2.isLt
          nlinarith [p.1.isLt]⟩
        invFun := fun k ↦ (⟨k.val % n, Nat.mod_lt k.val hn⟩, ⟨k.val / n, hdiv_lt k⟩)
        left_inv := fun ⟨i, r⟩ ↦ Prod.ext
          (Fin.ext (mul_add_mod_eq i.isLt)) (Fin.ext (mul_add_div_eq hn i.isLt))
        right_inv := fun k ↦ Fin.ext (by dsimp; rw [mul_comm, Nat.div_add_mod]) }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun ⟨i, r⟩ ↦ ?_
    dsimp [e, b]
    have h1 := mul_add_div_eq (i := r.val) hn i.isLt
    have h2 := mul_add_mod_eq (i := r.val) i.isLt
    congr 1; simp only [h1, h2]; ring
  have hvec : finToFinsupp b = (((μ u)⁻¹ : ℝ) : 𝕜) • contigBlock n (finToFinsupp a) u := by
    ext k
    rw [finToFinsupp_apply, smul_apply,
      contigBlock_apply (finToFinsupp_support_subset a) hn, finToFinsupp_apply, smul_eq_mul]
    have hmod : k % n < n := Nat.mod_lt k hn
    by_cases hk : k < M * n
    · simp [hk, hmod, b]
    · have hge : M ≤ k / n := by
        by_contra! hlt
        have hle : (k / n + 1) * n ≤ M * n := Nat.mul_le_mul_right n hlt
        have hdm : k = (k / n) * n + k % n := by rw [mul_comm, Nat.div_add_mod]
        nlinarith
      have hu0' : u (k / n) = 0 :=
        Finsupp.notMem_support_iff.1 fun hmem ↦ (not_lt.2 hge) (mem_range.1 (hu hmem))
      simp [hk, hu0']
  have hnorm_b : μ (finToFinsupp b) = μ.interleaveNorm u hu0 (finToFinsupp a) := by
    rw [hvec, μ.smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hu0),
      μ.interleaveNorm_apply u hu0 (finToFinsupp_support_subset a) hn]
    ring
  rw [hsum_eq, ← hnorm_b]
  exact hx b

end Blocks

/-! ### Section 4: Ultrafilter limits of spreading norms -/

section UltrafilterLimit

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Pointwise ultrafilter limit of a bounded sequence of real numbers. -/
lemma exists_ultrafilter_limit_Icc (f : ℕ → ℝ) {a b : ℝ} (𝒰 : Ultrafilter ℕ)
    (hf : ∀ n, f n ∈ Set.Icc a b) :
    ∃ L ∈ Set.Icc a b, Tendsto f (𝒰 : Filter ℕ) (𝓝 L) := by
  have hmem : Set.Icc a b ∈ 𝒰.map f := by
    change f ⁻¹' Set.Icc a b ∈ 𝒰
    exact Filter.univ_mem' hf
  obtain ⟨L, hL, hle⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map f) hmem
  exact ⟨L, hL, hle⟩

/-- Ultrafilter limit of a sequence of spreading norms. -/
def SpreadingNorm.ultrafilterLimit (μs : ℕ → SpreadingNorm 𝕜) (𝒰 : Ultrafilter ℕ) :
    SpreadingNorm 𝕜 :=
  let hlim (a : ℕ →₀ 𝕜) :=
    exists_ultrafilter_limit_Icc (fun j ↦ μs j a) 𝒰 fun j ↦
      ⟨(μs j).nonneg a, (μs j).le_sum_norm a⟩
  let L : (ℕ →₀ 𝕜) → ℝ := fun a ↦ Classical.choose (hlim a)
  have hL_tendsto (a : ℕ →₀ 𝕜) : Tendsto (fun j ↦ μs j a) (𝒰 : Filter ℕ) (𝓝 (L a)) :=
    (Classical.choose_spec (hlim a)).2
  { toFun := L
    nonneg' := fun a ↦ (Classical.choose_spec (hlim a)).1.1
    zero' := tendsto_nhds_unique (hL_tendsto 0) (by
      simp [SpreadingNorm.map_zero])
    triangle' := fun a b ↦
      le_of_tendsto_of_tendsto' (hL_tendsto (a + b)) ((hL_tendsto a).add (hL_tendsto b))
        fun j ↦ (μs j).triangle a b
    smul' := fun c a ↦
      tendsto_nhds_unique (hL_tendsto (c • a)) (by
        simpa [SpreadingNorm.smul] using (hL_tendsto a).const_mul ‖c‖)
    single_one' := tendsto_nhds_unique (hL_tendsto (Finsupp.single 0 1)) (by
      simp [SpreadingNorm.single_one])
    spreading' := fun φ hφ a ↦
      tendsto_nhds_unique (hL_tendsto (a.mapDomain φ)) (by
        simpa [SpreadingNorm.spreading _ hφ] using hL_tendsto a)
    suppression' := fun S a ↦
      le_of_tendsto_of_tendsto' (hL_tendsto (a.filter (· ∈ S))) (hL_tendsto a)
        fun j ↦ (μs j).suppression S a }

lemma SpreadingNorm.tendsto_ultrafilterLimit (μs : ℕ → SpreadingNorm 𝕜) (𝒰 : Ultrafilter ℕ)
    (a : ℕ →₀ 𝕜) :
    Tendsto (fun j ↦ μs j a) (𝒰 : Filter ℕ) (𝓝 (SpreadingNorm.ultrafilterLimit μs 𝒰 a)) := by
  change Tendsto (fun j ↦ μs j a) (𝒰 : Filter ℕ) (𝓝 (Classical.choose _))
  exact (Classical.choose_spec (exists_ultrafilter_limit_Icc (fun j ↦ μs j a) 𝒰 fun j ↦
    ⟨(μs j).nonneg a, (μs j).le_sum_norm a⟩)).2

lemma SpreadingNorm.ultrafilterLimit_isPhaseUncond (μs : ℕ → SpreadingNorm 𝕜) (𝒰 : Ultrafilter ℕ)
    {ζ : 𝕜} (hζ : ∀ j, (μs j).IsPhaseUncond ζ) :
    (SpreadingNorm.ultrafilterLimit μs 𝒰).IsPhaseUncond ζ := by
  intro s a
  refine tendsto_nhds_unique (tendsto_ultrafilterLimit μs 𝒰 (mulPhase ζ s a)) ?_
  have hEq : (fun j ↦ μs j (mulPhase ζ s a)) = (fun j ↦ μs j a) := funext fun j ↦ hζ j s a
  rw [hEq]
  exact tendsto_ultrafilterLimit μs 𝒰 a

/-- Finite representability in `X` is preserved under ultrafilter limits of spreading norms. -/
lemma SpreadingNorm.ultrafilterLimit_finRepIn {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (μs : ℕ → SpreadingNorm 𝕜) (𝒰 : Ultrafilter ℕ) (hFR : ∀ j, (μs j).FinRepIn X) :
    (SpreadingNorm.ultrafilterLimit μs 𝒰).FinRepIn X := by
  classical
  let μ := SpreadingNorm.ultrafilterLimit μs 𝒰
  intro n ε hε
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Fin.elim0, fun a ↦ by
      have ha : finToFinsupp a = 0 := by ext k; simp [finToFinsupp_apply]
      simp [ha, SpreadingNorm.map_zero]⟩
  set ε' : ℝ := min ε 1
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  set η : ℝ := ε' / (12 * (n : ℝ))
  have hη : 0 < η := by positivity
  have hS_comp : IsCompact (Metric.sphere (0 : Fin n → 𝕜) 1) :=
    @isCompact_sphere _ _ (FiniteDimensional.proper_rclike 𝕜 (Fin n → 𝕜)) 0 1
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.1 hS_comp.totallyBounded η hη
  let Net : Finset (Fin n → 𝕜) := ht_fin.toFinset
  have hmem (b : Fin n → 𝕜) :
      {j : ℕ | |μs j (finToFinsupp b) - μ (finToFinsupp b)| < ε' / 12} ∈ (𝒰 : Filter ℕ) :=
    Metric.tendsto_nhds.1 (tendsto_ultrafilterLimit μs 𝒰 (finToFinsupp b)) (ε' / 12) (by positivity)
  have hall : {j : ℕ | ∀ b ∈ Net,
      |μs j (finToFinsupp b) - μ (finToFinsupp b)| < ε' / 12} ∈ (𝒰 : Filter ℕ) := by
    have hEq : {j : ℕ | ∀ b ∈ Net,
        |μs j (finToFinsupp b) - μ (finToFinsupp b)| < ε' / 12} =
        ⋂ b ∈ Net, {j : ℕ | |μs j (finToFinsupp b) - μ (finToFinsupp b)| < ε' / 12} := by
      ext j; simp
    rw [hEq]
    exact Filter.biInter_finset_mem Net |>.2 fun b _ ↦ hmem b
  obtain ⟨j, hj⟩ := Filter.nonempty_of_mem hall
  obtain ⟨x, hx⟩ := hFR j n (by positivity : 0 < ε' / 4)
  refine ⟨x, fun a ↦ ?_⟩
  by_cases ha0 : a = 0
  · subst ha0
    simp [finToFinsupp_zero, SpreadingNorm.map_zero]
  have hna_pos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  let u : Fin n → 𝕜 := ((‖a‖⁻¹ : ℝ) : 𝕜) • a
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hna_pos.ne']
  have hu_sphere : u ∈ Metric.sphere (0 : Fin n → 𝕜) 1 := by
    simp [hu_norm]
  have hge1 : ∀ ν : SpreadingNorm 𝕜, 1 ≤ ν (finToFinsupp u) := by
    intro ν
    have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup univ hne (fun i : Fin n ↦ ‖u i‖₊)
    have hnorm_eq : ‖u‖ = ‖u i₀‖ := by
      rw [Pi.norm_def, hi₀]; rfl
    have hle := ν.norm_apply_le (finToFinsupp u) i₀.val
    rw [finToFinsupp_apply] at hle
    simp only [i₀.isLt, ↓reduceDIte] at hle
    linarith [hnorm_eq, hu_norm]
  have hcov := ht_cov hu_sphere
  simp only [Set.mem_iUnion, Metric.mem_ball, dist_eq_norm] at hcov
  obtain ⟨b, hbt, hbu⟩ := hcov
  have hbNet : b ∈ Net := ht_fin.mem_toFinset.2 hbt
  have hdiff_le : ∀ ν : SpreadingNorm 𝕜,
      |ν (finToFinsupp u) - ν (finToFinsupp b)| ≤ ε' / 12 := by
    intro ν
    calc |ν (finToFinsupp u) - ν (finToFinsupp b)|
        ≤ ν (finToFinsupp u - finToFinsupp b) := ν.abs_sub_le _ _
      _ = ν (finToFinsupp (u - b)) := by rw [finToFinsupp_sub]
      _ ≤ ∑ k ∈ (finToFinsupp (u - b)).support, ‖finToFinsupp (u - b) k‖ := ν.le_sum_norm _
      _ ≤ ∑ k ∈ range n, ‖finToFinsupp (u - b) k‖ :=
            sum_le_sum_of_subset_of_nonneg (finToFinsupp_support_subset _) fun _ _ _ ↦ norm_nonneg _
      _ ≤ ∑ _k ∈ range n, η := sum_le_sum fun k hk ↦ by
            rw [finToFinsupp_apply]
            have hkn : k < n := mem_range.1 hk
            simp only [hkn, ↓reduceDIte, Pi.sub_apply]
            exact (norm_le_pi_norm (u - b) ⟨k, hkn⟩).trans hbu.le
      _ = (n : ℝ) * η := by simp
      _ = ε' / 12 := by dsimp [η]; field_simp [(Nat.cast_pos.2 hn).ne']
  have hclose : |μs j (finToFinsupp u) - μ (finToFinsupp u)| ≤ ε' / 4 := by
    have h1 := hdiff_le (μs j)
    have h2 := hdiff_le μ
    have h3 := (hj b hbNet).le
    have htri : |μs j (finToFinsupp u) - μ (finToFinsupp u)| ≤
        |μs j (finToFinsupp u) - μs j (finToFinsupp b)| +
        |μs j (finToFinsupp b) - μ (finToFinsupp b)| +
        |μ (finToFinsupp u) - μ (finToFinsupp b)| := by
      have hstep := _root_.abs_sub_le (μs j (finToFinsupp u)) (μs j (finToFinsupp b))
        (μ (finToFinsupp u))
      have hstep2 := _root_.abs_sub_le (μs j (finToFinsupp b)) (μ (finToFinsupp b))
        (μ (finToFinsupp u))
      rw [abs_sub_comm (μ (finToFinsupp b)) (μ (finToFinsupp u))] at hstep2
      linarith
    linarith
  have hμu_ge1 : 1 ≤ μ (finToFinsupp u) := hge1 μ
  have hμsj_lo : (1 - ε' / 4) * μ (finToFinsupp u) ≤ μs j (finToFinsupp u) := by
    have := (abs_le.1 hclose).1
    nlinarith
  have hμsj_hi : μs j (finToFinsupp u) ≤ (1 + ε' / 4) * μ (finToFinsupp u) := by
    have := (abs_le.1 hclose).2
    nlinarith
  have hxu := hx u
  have hnorm_u_lo : (1 - ε') * μ (finToFinsupp u) ≤ ‖∑ i : Fin n, u i • x i‖ := by
    have h1 : (1 - ε') * μ (finToFinsupp u) ≤
        (1 - ε' / 4) * ((1 - ε' / 4) * μ (finToFinsupp u)) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left hμsj_lo (show 0 ≤ 1 - ε' / 4 by linarith)
    linarith [hxu.1]
  have hnorm_u_hi : ‖∑ i : Fin n, u i • x i‖ ≤ (1 + ε') * μ (finToFinsupp u) := by
    have h1 : (1 + ε' / 4) * ((1 + ε' / 4) * μ (finToFinsupp u)) ≤
        (1 + ε') * μ (finToFinsupp u) := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left hμsj_hi (show 0 ≤ 1 + ε' / 4 by linarith)
    linarith [hxu.2]
  have ha_eq : a = ((‖a‖ : ℝ) : 𝕜) • u := by
    ext i
    simp only [u, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hna_pos.ne', map_one, one_mul]
  have hsum_scale : ‖∑ i : Fin n, a i • x i‖ = ‖a‖ * ‖∑ i : Fin n, u i • x i‖ := by
    conv_lhs => rw [ha_eq]
    have hrewrite : ∑ i : Fin n, (((‖a‖ : ℝ) : 𝕜) • u) i • x i =
        ((‖a‖ : ℝ) : 𝕜) • ∑ i : Fin n, u i • x i := by
      rw [smul_sum]
      exact sum_congr rfl fun i _ ↦ by simp [smul_smul]
    rw [hrewrite, norm_smul, RCLike.norm_ofReal, abs_of_pos hna_pos]
  have hμ_scale : μ (finToFinsupp a) = ‖a‖ * μ (finToFinsupp u) := by
    conv_lhs => rw [ha_eq, finToFinsupp_smul, μ.smul, RCLike.norm_ofReal, abs_of_pos hna_pos]
  rw [hsum_scale, hμ_scale]
  constructor
  · calc (1 - ε) * (‖a‖ * μ (finToFinsupp u))
        ≤ (1 - ε') * (‖a‖ * μ (finToFinsupp u)) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hna_pos.le (μ.nonneg _))
      _ = ‖a‖ * ((1 - ε') * μ (finToFinsupp u)) := by ring
      _ ≤ ‖a‖ * ‖∑ i : Fin n, u i • x i‖ := mul_le_mul_of_nonneg_left hnorm_u_lo hna_pos.le
  · calc ‖a‖ * ‖∑ i : Fin n, u i • x i‖
        ≤ ‖a‖ * ((1 + ε') * μ (finToFinsupp u)) := mul_le_mul_of_nonneg_left hnorm_u_hi hna_pos.le
      _ = (1 + ε') * (‖a‖ * μ (finToFinsupp u)) := by ring
      _ ≤ (1 + ε) * (‖a‖ * μ (finToFinsupp u)) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hna_pos.le (μ.nonneg _))

end UltrafilterLimit

end TauCeti

end
