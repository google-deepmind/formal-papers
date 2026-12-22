module

public import PaperLib.Combinatorics.SimpleGraph.DistanceRegular
public import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

/-!
# Completely Regular Codes in Finite Simple Graphs and Two-Valued Eigenvectors

This module develops graph-theoretic completely regular codes
(`SimpleGraph.IsCompletelyRegularCode`) on `SimpleGraph V`, their intersection parameters and
tridiagonal intersection matrices (`SimpleGraph.IsCompletelyRegularCode.intersectionMatrix`),
Lloyd's eigenvalue theorem (`SimpleGraph.IsCompletelyRegularCode.isRoot_charpoly`), and the
two-valued eigenvector characterizations
(`SimpleGraph.IsCompletelyRegularCode.twoValuedIndicator_mulVec_of_radius_one`,
`SimpleGraph.exists_isCompletelyRegularCode_of_two_valued_eigenvector`, and
`SimpleGraph.exists_pm_one_eigenvector_iff_isCompletelyRegularCode_symm`):

1. **Distance partitions & covering radius**: `SimpleGraph.codeDist`, `SimpleGraph.codeShell`,
   `SimpleGraph.coveringRadius`.
2. **Completely regular codes & Lloyd's theorem**: `SimpleGraph.IsCompletelyRegularCode`,
   `SimpleGraph.isCompletelyRegularCode_iff`,
   `SimpleGraph.IsCompletelyRegularCode.intersectionMatrix`,
   `SimpleGraph.IsCompletelyRegularCode.isEquitablePartition`,
   `SimpleGraph.IsCompletelyRegularCode.charpoly_dvd`, and
   `SimpleGraph.IsCompletelyRegularCode.isRoot_charpoly`.
3. **Covering radius `ρ = 1` & two-valued eigenvectors**:
   - Every `ρ = 1` completely regular code `C` with parameters `(β₀; γ₁)` and eigenvalue `θ ≠ k`
     satisfies `θ = α₀ - γ₁ = k - β₀ - γ₁` and produces the two-valued `θ`-eigenvector
     `β₀ • χ_C - γ₁ • χ_{V \ C}` (`β₀ > 0, γ₁ > 0`).
   - Conversely, any non-constant two-valued `θ`-eigenvector of a connected `k`-regular graph
     arises from the level set `C = {v | u v = a}` as a `ρ = 1` completely regular code with
     eigenvalue `θ` (necessarily `θ ≠ k`).
   - Consequently, for `θ ≠ k`, a connected `k`-regular graph admits a `{±1}`-valued
     `θ`-eigenvector if and only if it admits a `ρ = 1` completely regular code with symmetric
     intersection array `{β₀; β₀}` and eigenvalue `θ`.
4. **Concrete examples & boundary sharpness (`θ = k`)**:
   - In `K_4` (`⊤ : SimpleGraph (Fin 4)`), a singleton `{0}` is a `ρ = 1` completely regular code
     with intersection array `{3; 1}` and eigenvalue `-1`; a `2`-element subset `{0, 1}` has
     symmetric array `{2; 2}`, yielding a `{±1}`-valued `(-1)`-eigenvector.
   - At `θ = k`, the all-ones vector `(1, 1, 1, 1)` is a `{±1}`-valued `3`-eigenvector on `K_4`
     that is constant (`top_fin_four_valency_eigenvector_sharpness`).

## Main declarations

- `SimpleGraph.codeDist`, `SimpleGraph.codeDist_def`, `SimpleGraph.codeShell`,
  `SimpleGraph.codeShell_def`, `SimpleGraph.mem_codeShell`, `SimpleGraph.codeDist_eq_zero_iff`,
  `SimpleGraph.codeShell_zero`, `SimpleGraph.codeDist_le_add_one_of_adj`,
  `SimpleGraph.coveringRadius`, `SimpleGraph.coveringRadius_def`,
  `SimpleGraph.codeDist_le_coveringRadius`, `SimpleGraph.exists_codeDist_eq_coveringRadius`
- `SimpleGraph.IsCompletelyRegularCode`, `SimpleGraph.isCompletelyRegularCode_iff`,
  `SimpleGraph.IsCompletelyRegularCode.intersectionMatrix`,
  `SimpleGraph.IsCompletelyRegularCode.intersectionMatrix_def`,
  `SimpleGraph.IsCompletelyRegularCode.intersectionMatrix_apply`,
  `SimpleGraph.IsCompletelyRegularCode.isEquitablePartition`,
  `SimpleGraph.IsCompletelyRegularCode.charpoly_dvd`,
  `SimpleGraph.IsCompletelyRegularCode.isRoot_charpoly`
- `SimpleGraph.twoValuedIndicator`, `SimpleGraph.twoValuedIndicator_def`,
  `SimpleGraph.twoValuedIndicator_apply`,
  `SimpleGraph.IsCompletelyRegularCode.twoValuedIndicator_mulVec_of_radius_one`,
  `SimpleGraph.IsCompletelyRegularCode.eigenvalue_of_radius_one`,
  `SimpleGraph.exists_isCompletelyRegularCode_of_two_valued_eigenvector`,
  `SimpleGraph.exists_pm_one_eigenvector_iff_isCompletelyRegularCode_symm`
- `SimpleGraph.top_fin_four_singleton_isCompletelyRegularCode`,
  `SimpleGraph.top_fin_four_pair_isCompletelyRegularCode`,
  `SimpleGraph.top_fin_four_valency_eigenvector_sharpness`

## References

* E. A. Bespalov, I. Yu. Mogilnykh, K. V. Vorob'ev, *$L_{\infty}$ norm minimization for
  nowhere-zero integer eigenvectors of the block graphs of Steiner triple systems and Johnson
  graphs*, arXiv:2304.00922 (2023) (source licensed under CC0 1.0).
-/

public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Distance Partitions and Covering Radius in Graphs -/

section DistancePartition

variable {V : Type*}

/-- Extended distance `edist_G(x, C) = ⨅ c ∈ C, G.edist x c` from a vertex `x` to a subset
`C : Set V`. -/
@[expose]
noncomputable def codeDist (G : SimpleGraph V) (C : Set V) (x : V) : ℕ∞ :=
  ⨅ c ∈ C, G.edist x c

/-- Definitional unfolding of `SimpleGraph.codeDist`. -/
theorem codeDist_def (G : SimpleGraph V) (C : Set V) (x : V) :
    G.codeDist C x = ⨅ c ∈ C, G.edist x c := rfl

/-- The `i`-th distance shell `C_i = {x : V | G.codeDist C x = i}` around `C`. -/
@[expose]
def codeShell (G : SimpleGraph V) (C : Set V) (i : ℕ) : Set V :=
  {x : V | G.codeDist C x = (i : ℕ∞)}

/-- Definitional unfolding of `SimpleGraph.codeShell`. -/
theorem codeShell_def (G : SimpleGraph V) (C : Set V) (i : ℕ) :
    G.codeShell C i = {x : V | G.codeDist C x = (i : ℕ∞)} := rfl

@[simp, grind =]
theorem mem_codeShell {G : SimpleGraph V} {C : Set V} {i : ℕ} {x : V} :
    x ∈ G.codeShell C i ↔ G.codeDist C x = (i : ℕ∞) := Iff.rfl

/-- `G.codeDist C x = 0` if and only if `x ∈ C`. -/
@[simp, grind =]
theorem codeDist_eq_zero_iff {G : SimpleGraph V} {C : Set V} {x : V} :
    G.codeDist C x = 0 ↔ x ∈ C := by
  rw [codeDist_def]
  constructor
  · intro h
    by_contra hx
    have hge : ∀ c ∈ C, (1 : ℕ∞) ≤ G.edist x c := fun c hc ↦ by
      have hne : x ≠ c := fun heq ↦ hx (heq ▸ hc)
      by_contra hlt
      push Not at hlt
      have h0 : G.edist x c = 0 := Order.lt_one_iff.mp hlt
      exact hne (edist_eq_zero_iff.mp h0)
    have hinf : (1 : ℕ∞) ≤ ⨅ c ∈ C, G.edist x c := le_iInf fun c ↦ le_iInf fun hc ↦ hge c hc
    rw [h] at hinf
    exact absurd hinf (by decide)
  · intro hx
    exact le_antisymm ((iInf₂_le x hx).trans_eq (by simp)) (show (0 : ℕ∞) ≤ _ from bot_le)

/-- The `0`-th distance shell `G.codeShell C 0` is `C` itself. -/
@[simp]
theorem codeShell_zero (G : SimpleGraph V) (C : Set V) :
    G.codeShell C 0 = C := by
  ext x; simp

/-- Triangle-inequality bound between adjacent vertices: if `G.Adj x y`, then
`G.codeDist C x ≤ G.codeDist C y + 1`. -/
theorem codeDist_le_add_one_of_adj {G : SimpleGraph V} {C : Set V} {x y : V}
    (hxy : G.Adj x y) : G.codeDist C x ≤ G.codeDist C y + 1 := by
  rw [codeDist_def, codeDist_def, ENat.iInf_add]
  refine iInf_mono fun c ↦ ?_
  by_cases hc : c ∈ C
  · simp only [hc, iInf_pos]
    calc G.edist x c ≤ G.edist x y + G.edist y c := G.edist_triangle
      _ = 1 + G.edist y c := by rw [edist_eq_one_iff_adj.mpr hxy]
      _ = G.edist y c + 1 := add_comm _ _
  · simp [hc]

/-- If `C` is nonempty and `G` is connected, then `G.codeDist C x ≠ ⊤` for every vertex `x`. -/
theorem codeDist_ne_top_of_nonempty_of_connected {G : SimpleGraph V}
    (hG : G.Connected) {C : Set V} (hC : C.Nonempty) (x : V) :
    G.codeDist C x ≠ ⊤ := by
  obtain ⟨c, hc⟩ := hC
  have hle : G.codeDist C x ≤ G.edist x c := iInf₂_le c hc
  exact ne_top_of_le_ne_top (edist_ne_top_iff_reachable.mpr (hG x c)) hle

/-- In a connected graph with a nonempty code `C`, `G.codeDist C x` is attained as `G.edist x c`
for some `c ∈ C`. -/
theorem exists_mem_code_edist_eq_codeDist {G : SimpleGraph V} (hG : G.Connected) {C : Set V}
    (hC : C.Nonempty) (x : V) : ∃ c ∈ C, G.edist x c = G.codeDist C x := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (codeDist_ne_top_of_nonempty_of_connected hG hC x)
  have hnot : ¬ ∀ c ∈ C, (k + 1 : ℕ∞) ≤ G.edist x c := by
    intro h
    have hinf : (k + 1 : ℕ∞) ≤ G.codeDist C x := le_iInf₂ h
    rw [← hk] at hinf
    have : k + 1 ≤ k := by exact_mod_cast hinf
    omega
  push Not at hnot
  obtain ⟨c, hc, hlt⟩ := hnot
  refine ⟨c, hc, le_antisymm ?_ (iInf₂_le c hc)⟩
  rw [← hk]
  exact Order.le_of_lt_add_one hlt

/-- Any vertex `x` with `G.codeDist C x = k + 1` in a connected graph has a neighbor `y` with
`G.codeDist C y = k`. -/
theorem exists_adj_codeDist_eq_of_eq_succ {G : SimpleGraph V} (hG : G.Connected) {C : Set V}
    (hC : C.Nonempty) {x : V} {k : ℕ} (hx : G.codeDist C x = ((k + 1 : ℕ) : ℕ∞)) :
    ∃ y : V, G.Adj x y ∧ G.codeDist C y = (k : ℕ∞) := by
  obtain ⟨c, hc, hxc⟩ := exists_mem_code_edist_eq_codeDist hG hC x
  rw [hx] at hxc
  have hd : G.dist x c = k + 1 := by
    rw [← (hG x c).coe_dist_eq_edist] at hxc
    exact Nat.cast_injective hxc
  obtain ⟨p, hp⟩ := (hG x c).exists_walk_length_eq_dist
  rw [hd] at hp
  cases p with
  | nil => simp at hp
  | @cons _ y _ hxy q =>
    have hq_len : q.length = k := by simp only [Walk.length_cons] at hp; omega
    have hyc : G.edist y c ≤ (k : ℕ∞) := (edist_le q).trans_eq (by simp [hq_len])
    have hy_le : G.codeDist C y ≤ (k : ℕ∞) := (iInf₂_le c hc).trans hyc
    have hx_le : ((k + 1 : ℕ) : ℕ∞) ≤ G.codeDist C y + 1 :=
      hx ▸ codeDist_le_add_one_of_adj hxy
    have hy_ge : (k : ℕ∞) ≤ G.codeDist C y := by
      have hne_top : G.codeDist C y ≠ ⊤ := codeDist_ne_top_of_nonempty_of_connected hG hC y
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne_top
      rw [← hm] at hx_le ⊢
      have hm_ge : k + 1 ≤ m + 1 := by exact_mod_cast hx_le
      exact Nat.cast_le.mpr (by omega)
    exact ⟨y, hxy, le_antisymm hy_le hy_ge⟩

/-- For finite `V`, the covering radius of `C : Set V` in `G` (using `(G.codeDist C x).toNat`),
totalized to `0` if `V` is empty. -/
@[expose]
noncomputable def coveringRadius [Fintype V] (G : SimpleGraph V) (C : Set V) : ℕ :=
  Finset.univ.sup fun x : V ↦ (G.codeDist C x).toNat

/-- Definitional unfolding of `SimpleGraph.coveringRadius`. -/
theorem coveringRadius_def [Fintype V] (G : SimpleGraph V) (C : Set V) :
    G.coveringRadius C = Finset.univ.sup fun x : V ↦ (G.codeDist C x).toNat := rfl

/-- When `G` is connected and `C` is nonempty, every vertex satisfies
`G.codeDist C x ≤ G.coveringRadius C`. -/
theorem codeDist_le_coveringRadius [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {C : Set V} (hC : C.Nonempty) (x : V) :
    G.codeDist C x ≤ (G.coveringRadius C : ℕ∞) := by
  have hne : G.codeDist C x ≠ ⊤ := codeDist_ne_top_of_nonempty_of_connected hG hC x
  have hle : (G.codeDist C x).toNat ≤ G.coveringRadius C :=
    Finset.le_sup (f := fun z : V ↦ (G.codeDist C z).toNat) (Finset.mem_univ x)
  rw [← ENat.natCast_toNat hne]
  exact Nat.cast_le.mpr hle

/-- On a finite nonempty vertex type `V`, `G.coveringRadius C` is attained when `G` is connected
and `C` is nonempty. -/
theorem exists_codeDist_eq_coveringRadius [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {C : Set V} (hC : C.Nonempty) :
    ∃ x : V, G.codeDist C x = (G.coveringRadius C : ℕ∞) := by
  have : Nonempty V := hG.nonempty
  obtain ⟨x, _, hx⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun z : V ↦ (G.codeDist C z).toNat
  have hne : G.codeDist C x ≠ ⊤ := codeDist_ne_top_of_nonempty_of_connected hG hC x
  refine ⟨x, ?_⟩
  rw [← ENat.natCast_toNat hne, ← hx, coveringRadius_def]

/-- When `G` is connected and `C` is nonempty, every distance shell `i ≤ G.coveringRadius C` is
nonempty. -/
theorem codeShell_nonempty_of_le_coveringRadius [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {C : Set V} (hC : C.Nonempty) :
    ∀ {i : ℕ}, i ≤ G.coveringRadius C → (G.codeShell C i).Nonempty := by
  suffices hdown : ∀ (k : ℕ), (∃ x : V, G.codeDist C x = (k : ℕ∞)) →
      ∀ i ≤ k, (G.codeShell C i).Nonempty by
    obtain ⟨x₀, hx₀⟩ := exists_codeDist_eq_coveringRadius hG hC
    exact hdown (G.coveringRadius C) ⟨x₀, hx₀⟩
  intro k hk
  induction k with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact hC.imp fun c hc ↦ (codeDist_eq_zero_iff.mpr hc)
  | succ k ih =>
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact hk
    · obtain ⟨x, hx⟩ := hk
      obtain ⟨y, _, hy⟩ := exists_adj_codeDist_eq_of_eq_succ hG hC hx
      exact ih ⟨y, hy⟩ i (by omega)

/-- When `G` is connected and `C` is nonempty, `G.coveringRadius C = 0` iff `C = Set.univ`. -/
theorem coveringRadius_eq_zero_iff [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {C : Set V} (hC : C.Nonempty) :
    G.coveringRadius C = 0 ↔ C = Set.univ := by
  constructor
  · intro h0
    ext x
    simp only [Set.mem_univ, iff_true]
    rw [← codeDist_eq_zero_iff (G := G)]
    have hle := codeDist_le_coveringRadius hG hC x
    rw [h0, Nat.cast_zero] at hle
    exact le_antisymm hle (show (0 : ℕ∞) ≤ _ from bot_le)
  · intro hU
    rw [coveringRadius_def]
    apply Nat.eq_zero_of_le_zero
    exact Finset.sup_le fun x _ ↦ by
      have : G.codeDist C x = 0 := codeDist_eq_zero_iff.mpr (hU ▸ Set.mem_univ x)
      simp [this]

end DistancePartition

/-! ### 2. Completely Regular Codes and Lloyd's Eigenvalue Theorem -/

section CompletelyRegularCodes

variable {V : Type*}

/-- A subset `C : Set V` is a **completely regular code** in `G` with covering radius `ρ` and
intersection parameters `α : Fin (ρ + 1) → ℕ`, `β : Fin (ρ + 1) → ℕ`, `γ : Fin (ρ + 1) → ℕ`
if `C` is nonempty, `G` has covering radius `ρ` around `C`, and every vertex `x ∈ C_i` (`i ≤ ρ`)
has exactly `α i` neighbors in `C_i`, `β i` neighbors in `C_{i+1}` (with `β ρ = 0`), and `γ i`
neighbors in `C_{i-1}` (with `γ 0 = 0`). -/
structure IsCompletelyRegularCode [Fintype V] (G : SimpleGraph V) (C : Set V) (ρ : ℕ)
    (α β γ : Fin (ρ + 1) → ℕ) : Prop where
  /-- The code `C` is nonempty. -/
  nonempty : C.Nonempty
  /-- Every vertex is at finite distance at most `ρ` from `C`. -/
  codeDist_le : ∀ x : V, G.codeDist C x ≤ (ρ : ℕ∞)
  /-- Covering radius `ρ` is attained by some vertex. -/
  exists_codeDist_eq : ∃ x : V, G.codeDist C x = (ρ : ℕ∞)
  /-- Intra-shell neighbor count in `C_i`. -/
  alpha_spec : ∀ (i : Fin (ρ + 1)) ⦃x : V⦄, x ∈ G.codeShell C i.val →
    (G.neighborSet x ∩ G.codeShell C i.val).ncard = α i
  /-- Forward-shell neighbor count in `C_{i+1}`. -/
  beta_spec : ∀ (i : Fin (ρ + 1)) ⦃x : V⦄, x ∈ G.codeShell C i.val →
    (G.neighborSet x ∩ G.codeShell C (i.val + 1)).ncard = β i
  /-- Backward-shell neighbor count (`0` at `i = 0`, otherwise in `C_{i-1}`). -/
  gamma_zero : γ 0 = 0
  /-- Backward-shell neighbor count in `C_{i-1}` for `0 < i`. -/
  gamma_spec : ∀ (i : Fin (ρ + 1)), 0 < i.val → ∀ ⦃x : V⦄, x ∈ G.codeShell C i.val →
    (G.neighborSet x ∩ G.codeShell C (i.val - 1)).ncard = γ i

/-- Characterization of `SimpleGraph.IsCompletelyRegularCode`. -/
theorem isCompletelyRegularCode_iff [Fintype V] (G : SimpleGraph V) (C : Set V) (ρ : ℕ)
    (α β γ : Fin (ρ + 1) → ℕ) :
    G.IsCompletelyRegularCode C ρ α β γ ↔
      C.Nonempty ∧
      (∀ x : V, G.codeDist C x ≤ (ρ : ℕ∞)) ∧
      (∃ x : V, G.codeDist C x = (ρ : ℕ∞)) ∧
      (∀ (i : Fin (ρ + 1)) ⦃x : V⦄, x ∈ G.codeShell C i.val →
        (G.neighborSet x ∩ G.codeShell C i.val).ncard = α i) ∧
      (∀ (i : Fin (ρ + 1)) ⦃x : V⦄, x ∈ G.codeShell C i.val →
        (G.neighborSet x ∩ G.codeShell C (i.val + 1)).ncard = β i) ∧
      γ 0 = 0 ∧
      (∀ (i : Fin (ρ + 1)), 0 < i.val → ∀ ⦃x : V⦄, x ∈ G.codeShell C i.val →
        (G.neighborSet x ∩ G.codeShell C (i.val - 1)).ncard = γ i) :=
  ⟨fun h ↦ ⟨h.nonempty, h.codeDist_le, h.exists_codeDist_eq, h.alpha_spec, h.beta_spec,
      h.gamma_zero, h.gamma_spec⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

namespace IsCompletelyRegularCode

/-- In any completely regular code of covering radius `ρ`, `β ⟨ρ, _⟩ = 0`. -/
theorem beta_last [Fintype V] {G : SimpleGraph V} {C : Set V} {ρ : ℕ}
    {α β γ : Fin (ρ + 1) → ℕ} (hC : G.IsCompletelyRegularCode C ρ α β γ) :
    β ⟨ρ, Nat.lt_succ_self ρ⟩ = 0 := by
  obtain ⟨x, hx⟩ := hC.exists_codeDist_eq
  have hmem : x ∈ G.codeShell C ρ := hx
  have hemp : G.neighborSet x ∩ G.codeShell C (ρ + 1) = ∅ := by
    ext y
    simp only [Set.mem_inter_iff, mem_codeShell, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hy
    have hle := hC.codeDist_le y
    rw [hy] at hle
    have : ρ + 1 ≤ ρ := by exact_mod_cast hle
    omega
  rw [← hC.beta_spec ⟨ρ, Nat.lt_succ_self ρ⟩ hmem, hemp, Set.ncard_empty]

/-- In any completely regular code, `G.coveringRadius C = ρ`. -/
theorem coveringRadius_eq [Fintype V] {G : SimpleGraph V} {C : Set V} {ρ : ℕ}
    {α β γ : Fin (ρ + 1) → ℕ} (hC : G.IsCompletelyRegularCode C ρ α β γ) :
    G.coveringRadius C = ρ := by
  rw [coveringRadius_def]
  apply le_antisymm
  · refine Finset.sup_le fun x _ ↦ ?_
    have hle := hC.codeDist_le x
    have hne : G.codeDist C x ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top ρ) hle
    rw [← ENat.natCast_toNat hne] at hle
    exact_mod_cast hle
  · obtain ⟨x, hx⟩ := hC.exists_codeDist_eq
    have hle : (G.codeDist C x).toNat ≤ Finset.univ.sup (fun z : V ↦ (G.codeDist C z).toNat) :=
      Finset.le_sup (f := fun z : V ↦ (G.codeDist C z).toNat) (Finset.mem_univ x)
    simpa [hx] using hle

/-- In a connected graph, every shell `0..ρ` of a completely regular code is nonempty. -/
theorem codeShell_nonempty [Fintype V] {G : SimpleGraph V} (hG : G.Connected) {C : Set V} {ρ : ℕ}
    {α β γ : Fin (ρ + 1) → ℕ} (hC : G.IsCompletelyRegularCode C ρ α β γ) (i : Fin (ρ + 1)) :
    (G.codeShell C i.val).Nonempty :=
  codeShell_nonempty_of_le_coveringRadius hG hC.nonempty
    (by rw [hC.coveringRadius_eq]; exact Nat.lt_succ_iff.mp i.isLt)

/-- For a completely regular code in a `k`-regular graph, `α i + β i + γ i = k` for every `i ≤ ρ`.
-/
theorem alpha_add_beta_add_gamma_eq [Fintype V] {G : SimpleGraph V} {C : Set V} {k ρ : ℕ}
    {α β γ : Fin (ρ + 1) → ℕ} (hG : G.Connected) (hreg : ∀ x : V, (G.neighborSet x).ncard = k)
    (hC : G.IsCompletelyRegularCode C ρ α β γ) (i : Fin (ρ + 1)) :
    α i + β i + γ i = k := by
  classical
  obtain ⟨x, hx⟩ := hC.codeShell_nonempty hG i
  have hpart : G.neighborSet x =
      (G.neighborSet x ∩ G.codeShell C (i.val - 1)) ∪
        ((G.neighborSet x ∩ G.codeShell C i.val) ∪ (G.neighborSet x ∩ G.codeShell C (i.val +
            1))) := by
    ext y
    simp only [Set.mem_union, Set.mem_inter_iff, mem_codeShell]
    refine ⟨fun hy ↦ ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
    have hxy : G.codeDist C x ≤ G.codeDist C y + 1 := codeDist_le_add_one_of_adj hy
    have hyx : G.codeDist C y ≤ G.codeDist C x + 1 := codeDist_le_add_one_of_adj hy.symm
    have hne : G.codeDist C y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top ρ) (hC.codeDist_le y)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    have hx' : G.codeDist C x = (i.val : ℕ∞) := hx
    rw [hx', ← hm] at hxy hyx
    have hm1 : i.val ≤ m + 1 := by exact_mod_cast hxy
    have hm2 : m ≤ i.val + 1 := by exact_mod_cast hyx
    rcases (by omega : m = i.val - 1 ∨ m = i.val ∨ m = i.val + 1) with rfl | rfl | rfl
    · exact Or.inl ⟨hy, hm.symm⟩
    · exact Or.inr (Or.inl ⟨hy, hm.symm⟩)
    · exact Or.inr (Or.inr ⟨hy, hm.symm⟩)
  by_cases hi0 : i.val = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    subst hi_eq
    have hemp_sub : ∀ y ∈ G.neighborSet x ∩ G.codeShell C 0,
        y ∉ G.neighborSet x ∩ G.codeShell C 1 := fun y hy hy1 ↦ by
      have h0 : G.codeDist C y = 0 := hy.2
      have h1 : G.codeDist C y = 1 := hy1.2
      rw [h0] at h1
      exact absurd h1 (by decide)
    have hsub_eq : G.neighborSet x =
        (G.neighborSet x ∩ G.codeShell C 0) ∪ (G.neighborSet x ∩ G.codeShell C 1) := by
      rw [hpart]
      ext y
      simp only [Set.mem_union, Set.mem_inter_iff, mem_codeShell]
      tauto
    have hdisj : Disjoint (G.neighborSet x ∩ G.codeShell C 0)
        (G.neighborSet x ∩ G.codeShell C 1) :=
      Set.disjoint_left.mpr hemp_sub
    have hncard := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
    rw [← hsub_eq, hreg x] at hncard
    have h0' : (G.neighborSet x ∩ G.codeShell C 0).ncard = α 0 := hC.alpha_spec 0 hx
    have h1' : (G.neighborSet x ∩ G.codeShell C 1).ncard = β 0 := hC.beta_spec 0 hx
    rw [h0', h1'] at hncard
    rw [hC.gamma_zero, add_zero, hncard]
  · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
    have hd1 : Disjoint (G.neighborSet x ∩ G.codeShell C i.val)
        (G.neighborSet x ∩ G.codeShell C (i.val + 1)) :=
      Set.disjoint_left.mpr fun y h1 h2 ↦ by
        have e1 : G.codeDist C y = (i.val : ℕ∞) := h1.2
        have e2 : G.codeDist C y = ((i.val + 1 : ℕ) : ℕ∞) := h2.2
        rw [e1] at e2
        have : i.val = i.val + 1 := by exact_mod_cast e2
        omega
    have hd2 : Disjoint (G.neighborSet x ∩ G.codeShell C (i.val - 1))
        ((G.neighborSet x ∩ G.codeShell C i.val) ∪ (G.neighborSet x ∩ G.codeShell C (i.val + 1))) :=
      Set.disjoint_left.mpr fun y h0 h12 ↦ by
        have e0 : G.codeDist C y = ((i.val - 1 : ℕ) : ℕ∞) := h0.2
        rcases h12 with h1 | h2
        · have e1 : G.codeDist C y = (i.val : ℕ∞) := h1.2
          rw [e0] at e1
          have : i.val - 1 = i.val := by exact_mod_cast e1
          omega
        · have e2 : G.codeDist C y = ((i.val + 1 : ℕ) : ℕ∞) := h2.2
          rw [e0] at e2
          have : i.val - 1 = i.val + 1 := by exact_mod_cast e2
          omega
    have hnc := Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _)
    have hnc1 := Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _)
    rw [← hpart, hreg x, hnc1, hC.gamma_spec i hi_pos hx, hC.alpha_spec i hx,
      hC.beta_spec i hx] at hnc
    omega

/-- The tridiagonal `(ρ + 1) × (ρ + 1)` intersection matrix of a completely regular code with
parameters `(α, β, γ)`. -/
@[expose]
def intersectionMatrix {ρ : ℕ} (α β γ : Fin (ρ + 1) → ℕ) :
    Matrix (Fin (ρ + 1)) (Fin (ρ + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.val = j.val then (α i : ℝ)
    else if i.val + 1 = j.val then (β i : ℝ)
    else if j.val + 1 = i.val then (γ i : ℝ)
    else 0

/-- Definitional unfolding of `intersectionMatrix`. -/
theorem intersectionMatrix_def {ρ : ℕ} (α β γ : Fin (ρ + 1) → ℕ) :
    intersectionMatrix α β γ = Matrix.of fun i j ↦
      if i.val = j.val then (α i : ℝ)
      else if i.val + 1 = j.val then (β i : ℝ)
      else if j.val + 1 = i.val then (γ i : ℝ)
      else 0 := rfl

@[simp, grind =]
theorem intersectionMatrix_apply {ρ : ℕ} (α β γ : Fin (ρ + 1) → ℕ) (i j : Fin (ρ + 1)) :
    intersectionMatrix α β γ i j =
      if i.val = j.val then (α i : ℝ)
      else if i.val + 1 = j.val then (β i : ℝ)
      else if j.val + 1 = i.val then (γ i : ℝ)
      else 0 := rfl

/-- The shell partition `π x = ⟨(G.codeDist C x).toNat, _⟩ : Fin (ρ + 1)` associated to a
completely regular code. -/
@[expose]
noncomputable def shellMap [Fintype V] {G : SimpleGraph V} {C : Set V} {ρ : ℕ}
    {α β γ : Fin (ρ + 1) → ℕ} (hC : G.IsCompletelyRegularCode C ρ α β γ) (x : V) :
    Fin (ρ + 1) :=
  ⟨(G.codeDist C x).toNat, by
    have hle := hC.codeDist_le x
    have hne : G.codeDist C x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top ρ) hle
    rw [← ENat.natCast_toNat hne] at hle
    exact Nat.lt_succ_of_le (by exact_mod_cast hle)⟩

private lemma shellMap_eq_iff [Fintype V] {G : SimpleGraph V} {C : Set V} {ρ : ℕ}
    {α β γ : Fin (ρ + 1) → ℕ} (hC : G.IsCompletelyRegularCode C ρ α β γ)
    (x : V) (j : Fin (ρ + 1)) :
    hC.shellMap x = j ↔ x ∈ G.codeShell C j.val := by
  have hne : G.codeDist C x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top ρ) (hC.codeDist_le x)
  rw [Fin.ext_iff]
  constructor
  · intro h
    change (G.codeDist C x).toNat = j.val at h
    change G.codeDist C x = (j.val : ℕ∞)
    rw [← ENat.natCast_toNat hne, h]
  · intro h
    have hx : G.codeDist C x = (j.val : ℕ∞) := h
    change (G.codeDist C x).toNat = j.val
    rw [hx, ENat.toNat_natCast]

/-- In a connected graph, `hC.shellMap : V → Fin (ρ + 1)` is surjective. -/
theorem shellMap_surjective [Fintype V] {G : SimpleGraph V} (hG : G.Connected)
    {C : Set V} {ρ : ℕ} {α β γ : Fin (ρ + 1) → ℕ}
    (hC : G.IsCompletelyRegularCode C ρ α β γ) :
    Function.Surjective hC.shellMap := fun j ↦ by
  obtain ⟨x, hx⟩ := hC.codeShell_nonempty hG j
  exact ⟨x, (hC.shellMap_eq_iff x j).mpr hx⟩

/-- **Equitable partition theorem for completely regular codes**: `hC.shellMap` is an equitable
partition of `G.adjMatrix ℝ` with quotient matrix `intersectionMatrix α β γ`. -/
theorem isEquitablePartition [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Set V} {ρ : ℕ} {α β γ : Fin (ρ + 1) → ℕ}
    (hC : G.IsCompletelyRegularCode C ρ α β γ) :
    Matrix.IsEquitablePartition hC.shellMap (intersectionMatrix α β γ) (G.adjMatrix ℝ) := by
  classical
  intro x b
  set i := hC.shellMap x
  have hxi : x ∈ G.codeShell C i.val := (hC.shellMap_eq_iff x i).mp rfl
  have hsum_card :
      ∑ y ∈ Finset.univ.filter (fun y : V ↦ hC.shellMap y = b), G.adjMatrix ℝ x y =
        ((G.neighborSet x ∩ G.codeShell C b.val).ncard : ℝ) := by
    have hsum_ite : ∀ y : V, (if hC.shellMap y = b then G.adjMatrix ℝ x y else 0) =
        if y ∈ G.neighborSet x ∩ G.codeShell C b.val then (1 : ℝ) else 0 := by
      intro y
      by_cases hy1 : G.Adj x y <;> by_cases hy2 : hC.shellMap y = b
      · have hy1' : y ∈ G.neighborSet x := hy1
        have hy2' : y ∈ G.codeShell C b.val := (hC.shellMap_eq_iff y b).mp hy2
        simp [adjMatrix_apply, hy1, hy1', hy2, hy2']
      · have hy2' : y ∉ G.codeShell C b.val := fun h ↦ hy2 ((hC.shellMap_eq_iff y b).mpr h)
        simp [hy2, hy2']
      · have hy1' : y ∉ G.neighborSet x := hy1
        simp [adjMatrix_apply, hy1, hy1', hy2]
      · simp [hy2, hy1]
    rw [Finset.sum_filter]
    simp_rw [hsum_ite, Finset.sum_boole, ← Set.ncard_coe_finset]
    congr 2
    ext y
    simp
  rw [hsum_card, intersectionMatrix_apply]
  by_cases heq : i.val = b.val
  · have hb : b = i := Fin.ext heq.symm
    subst hb
    simp [hC.alpha_spec i hxi]
  · by_cases hsucc : i.val + 1 = b.val
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
        ite_eq_left_iff.mpr (fun h ↦ absurd hsucc h), ← hsucc, hC.beta_spec i hxi]
    · by_cases hpred : b.val + 1 = i.val
      · have hi_pos : 0 < i.val := by omega
        have hb_eq : b.val = i.val - 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hsucc),
          ite_eq_left_iff.mpr (fun h ↦ absurd hpred h), hb_eq, hC.gamma_spec i hi_pos hxi]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hsucc),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hpred)]
        have hemp : G.neighborSet x ∩ G.codeShell C b.val = ∅ := by
          ext y
          simp only [Set.mem_inter_iff, mem_codeShell, Set.mem_empty_iff_false, iff_false, not_and]
          intro hy hyb
          have h1 : G.codeDist C x ≤ G.codeDist C y + 1 := codeDist_le_add_one_of_adj hy
          have h2 : G.codeDist C y ≤ G.codeDist C x + 1 := codeDist_le_add_one_of_adj hy.symm
          have hx' : G.codeDist C x = (i.val : ℕ∞) := hxi
          rw [hx', hyb] at h1 h2
          have h1' : i.val ≤ b.val + 1 := by exact_mod_cast h1
          have h2' : b.val ≤ i.val + 1 := by exact_mod_cast h2
          omega
        rw [hemp, Set.ncard_empty, Nat.cast_zero]

/-- **Lloyd's divisibility theorem**: for any completely regular code `C` of covering radius `ρ`
in a connected finite simple graph `G`, `(intersectionMatrix α β γ).charpoly` divides
`(G.adjMatrix ℝ).charpoly`. -/
theorem charpoly_dvd [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {C : Set V} {ρ : ℕ} {α β γ : Fin (ρ + 1) → ℕ}
    (hC : G.IsCompletelyRegularCode C ρ α β γ) :
    (intersectionMatrix α β γ).charpoly ∣ (G.adjMatrix ℝ).charpoly :=
  hC.isEquitablePartition.charpoly_dvd (hC.shellMap_surjective hG)

/-- **Lloyd's eigenvalue theorem**: every eigenvalue of a completely regular code in a connected
finite simple graph is an adjacency eigenvalue of `G`. -/
theorem isRoot_charpoly [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {C : Set V} {ρ : ℕ} {α β γ : Fin (ρ + 1) → ℕ}
    (hC : G.IsCompletelyRegularCode C ρ α β γ) {θ : ℝ}
    (hθ : (intersectionMatrix α β γ).charpoly.IsRoot θ) :
    (G.adjMatrix ℝ).charpoly.IsRoot θ :=
  hC.isEquitablePartition.isRoot_charpoly (hC.shellMap_surjective hG) hθ

end IsCompletelyRegularCode

end CompletelyRegularCodes

/-! ### 3. Covering Radius `ρ = 1` and Two-Valued Eigenvectors -/

section RadiusOneAndTwoValued

variable {V : Type*}

/-- The two-valued vector `a • χ_C - b • χ_{V \ C}` assigning `a` on `C` and `-b` on `Cᶜ`. -/
@[expose]
noncomputable def twoValuedIndicator (C : Set V) (a b : ℝ) (x : V) : ℝ :=
  by classical exact if x ∈ C then a else -b

/-- Definitional unfolding of `SimpleGraph.twoValuedIndicator`. -/
theorem twoValuedIndicator_def (C : Set V) (a b : ℝ) :
    twoValuedIndicator C a b = fun x ↦ by classical exact if x ∈ C then a else -b := rfl

@[simp, grind =]
theorem twoValuedIndicator_apply (C : Set V) [DecidablePred (· ∈ C)] (a b : ℝ) (x : V) :
    twoValuedIndicator C a b x = if x ∈ C then a else -b := by
  classical simp [twoValuedIndicator_def]

private lemma exists_adj_across_cut_of_connected {G : SimpleGraph V} (hG : G.Connected)
    {C : Set V} (hC : C.Nonempty) (hCc : Cᶜ.Nonempty) :
    ∃ u ∈ C, ∃ v ∉ C, G.Adj u v := by
  obtain ⟨u₀, hu₀⟩ := hC
  obtain ⟨v₀, hv₀⟩ := hCc
  obtain ⟨p⟩ := hG u₀ v₀
  have haux : ∀ {a b : V} (q : G.Walk a b), a ∈ C → b ∉ C → ∃ u ∈ C, ∃ v ∉ C, G.Adj u v := by
    intro a b q
    induction q with
    | nil => intro ha hb; exact False.elim (hb ha)
    | @cons x y z hxy _ ih =>
      intro hx hz
      by_cases hy : y ∈ C
      · exact ih hy hz
      · exact ⟨x, hx, y, hy, hxy⟩
  exact haux p hu₀ hv₀

private lemma codeShell_one_eq_compl_of_radius_one [Fintype V] {G : SimpleGraph V}
    {C : Set V} {α β γ : Fin 2 → ℕ} (hC : G.IsCompletelyRegularCode C 1 α β γ) :
    G.codeShell C 1 = Cᶜ := by
  ext x
  rw [mem_codeShell, Set.mem_compl_iff, ← codeDist_eq_zero_iff (G := G)]
  have hle := hC.codeDist_le x
  have hne : G.codeDist C x ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
  have hm1 : m ≤ 1 := by
    rw [← hm] at hle
    exact_mod_cast hle
  rw [← hm]
  rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp

private lemma codeDist_eq_one_of_notMem_of_radius_one [Fintype V] {G : SimpleGraph V}
    {C : Set V} {α β γ : Fin 2 → ℕ} (hC : G.IsCompletelyRegularCode C 1 α β γ)
    {x : V} (hx : x ∉ C) : G.codeDist C x = 1 := by
  change x ∈ G.codeShell C 1
  rw [codeShell_one_eq_compl_of_radius_one hC]
  exact hx

private lemma twoValuedIndicator_eq_comp_shellMap [Fintype V] {G : SimpleGraph V}
    {C : Set V} {α β γ : Fin 2 → ℕ} (hC : G.IsCompletelyRegularCode C 1 α β γ) (a b : ℝ) :
    twoValuedIndicator C a b = (![a, -b] : Fin 2 → ℝ) ∘ hC.shellMap := by
  classical
  ext x
  simp only [twoValuedIndicator_apply, Function.comp_apply]
  by_cases hx : x ∈ C
  · have h0 : hC.shellMap x = 0 := (hC.shellMap_eq_iff x 0).mpr (codeDist_eq_zero_iff.mpr hx)
    simp [hx, h0]
  · have h1 : hC.shellMap x = 1 :=
      (hC.shellMap_eq_iff x 1).mpr (codeDist_eq_one_of_notMem_of_radius_one hC hx)
    simp [hx, h1]

private lemma ncard_neighborSet_inter_add_compl [Finite V] (G : SimpleGraph V) (C : Set V)
    (x : V) :
    (G.neighborSet x ∩ C).ncard + (G.neighborSet x ∩ Cᶜ).ncard = (G.neighborSet x).ncard := by
  have hunion : G.neighborSet x = (G.neighborSet x ∩ C) ∪ (G.neighborSet x ∩ Cᶜ) := by
    ext y; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  have hdisj : Disjoint (G.neighborSet x ∩ C) (G.neighborSet x ∩ Cᶜ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), ← hunion]

private lemma adjMatrix_mulVec_twoValued_apply [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (C : Set V) (a b : ℝ) (x : V) :
    (G.adjMatrix ℝ *ᵥ twoValuedIndicator C a b) x =
      ((G.neighborSet x ∩ C).ncard : ℝ) * a + ((G.neighborSet x ∩ Cᶜ).ncard : ℝ) * (-b) := by
  classical
  simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, twoValuedIndicator_apply]
  have hterm : ∀ y : V,
      (if G.Adj x y then (1 : ℝ) else 0) * (if y ∈ C then a else -b) =
        (if y ∈ G.neighborSet x ∩ C then a else 0) +
          (if y ∈ G.neighborSet x ∩ Cᶜ then -b else 0) := fun y ↦ by
    by_cases hadj : G.Adj x y <;> by_cases hyC : y ∈ C <;> simp [hadj, hyC]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  congr 2
  · rw [← Set.ncard_coe_finset]
    congr 1
    exact congrArg Set.ncard (Set.ext fun y ↦ by simp)
  · rw [← Set.ncard_coe_finset]
    congr 1
    exact congrArg Set.ncard (Set.ext fun y ↦ by simp)

private lemma charpoly_fin_two_eval (M : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ) :
    M.charpoly.eval θ = (θ - M 0 0) * (θ - M 1 1) - M 0 1 * M 1 0 := by
  simp only [Matrix.charpoly_fin_two, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

/-- Positivity of `β 0`, `γ 1`, and the eigenvalue formula `θ = k - β 0 - γ 1` for a `ρ = 1`
completely regular code in a connected `k`-regular graph with `θ ≠ k`. -/
theorem IsCompletelyRegularCode.eigenvalue_of_radius_one [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℕ}
    (hreg : ∀ x : V, (G.neighborSet x).ncard = k)
    {C : Set V} {α β γ : Fin 2 → ℕ}
    (hC : G.IsCompletelyRegularCode C 1 α β γ)
    {θ : ℝ} (hθ_root : (IsCompletelyRegularCode.intersectionMatrix α β γ).charpoly.IsRoot θ)
    (hθ_ne : θ ≠ (k : ℝ)) :
    0 < β 0 ∧ 0 < γ 1 ∧ θ = (k : ℝ) - (β 0 : ℝ) - (γ 1 : ℝ) ∧
      (α 0 : ℝ) = (k : ℝ) - (β 0 : ℝ) ∧ (α 1 : ℝ) = (k : ℝ) - (γ 1 : ℝ) := by
  have hsum0 := hC.alpha_add_beta_add_gamma_eq hG hreg 0
  have hsum1 := hC.alpha_add_beta_add_gamma_eq hG hreg 1
  have hγ0 : γ 0 = 0 := hC.gamma_zero
  have hβ1 : β 1 = 0 := by simpa using hC.beta_last
  have hα0 : (α 0 : ℝ) = (k : ℝ) - (β 0 : ℝ) := by
    have : α 0 + β 0 = k := by rw [hγ0, add_zero] at hsum0; exact hsum0
    have : (α 0 : ℝ) + (β 0 : ℝ) = (k : ℝ) := by exact_mod_cast this
    linarith
  have hα1 : (α 1 : ℝ) = (k : ℝ) - (γ 1 : ℝ) := by
    have : α 1 + γ 1 = k := by rw [hβ1, add_zero] at hsum1; exact hsum1
    have : (α 1 : ℝ) + (γ 1 : ℝ) = (k : ℝ) := by exact_mod_cast this
    linarith
  let M : Matrix (Fin 2) (Fin 2) ℝ := IsCompletelyRegularCode.intersectionMatrix α β γ
  have hM_entries :
      M 0 0 = (k : ℝ) - (β 0 : ℝ) ∧ M 0 1 = (β 0 : ℝ) ∧
      M 1 0 = (γ 1 : ℝ) ∧ M 1 1 = (k : ℝ) - (γ 1 : ℝ) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [M, hα0]
    · simp [M]
    · simp [M]
    · simp [M, hα1]
  have hdet : M.charpoly.eval θ = (θ - (k : ℝ)) * (θ - ((k : ℝ) - (β 0 : ℝ) - (γ 1 : ℝ))) := by
    rw [charpoly_fin_two_eval M θ, hM_entries.1, hM_entries.2.1, hM_entries.2.2.1, hM_entries.2.2.2]
    ring
  rw [Polynomial.IsRoot.def, hdet, mul_eq_zero] at hθ_root
  have hθ_eq : θ = (k : ℝ) - (β 0 : ℝ) - (γ 1 : ℝ) := by
    rcases hθ_root with h0 | h0
    · exact False.elim (hθ_ne (sub_eq_zero.mp h0))
    · exact sub_eq_zero.mp h0
  have hCc : Cᶜ.Nonempty := by
    have h1 := hC.codeShell_nonempty hG 1
    change (G.codeShell C 1).Nonempty at h1
    rwa [codeShell_one_eq_compl_of_radius_one hC] at h1
  obtain ⟨u, hu, v, hv, huv⟩ := exists_adj_across_cut_of_connected hG hC.nonempty hCc
  have hβ_pos : 0 < β 0 := by
    have hu0 : u ∈ G.codeShell C 0 := codeDist_eq_zero_iff.mpr hu
    have hv1 : v ∈ G.codeShell C 1 := codeDist_eq_one_of_notMem_of_radius_one hC hv
    rw [← hC.beta_spec 0 hu0]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, huv, hv1⟩
  have hγ_pos : 0 < γ 1 := by
    have hv1 : v ∈ G.codeShell C 1 := codeDist_eq_one_of_notMem_of_radius_one hC hv
    have hu0 : u ∈ G.codeShell C 0 := codeDist_eq_zero_iff.mpr hu
    rw [← hC.gamma_spec 1 (by decide) hv1]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, huv.symm, hu0⟩
  exact ⟨hβ_pos, hγ_pos, hθ_eq, hα0, hα1⟩

private lemma matrix_fin_two_mulVec (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    M *ᵥ ![a, b] = ![M 0 0 * a + M 0 1 * b, M 1 0 * a + M 1 1 * b] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Forward direction of two-valued eigenvector correspondence**: every `ρ = 1` completely
regular code `C` in a connected `k`-regular graph with eigenvalue `θ ≠ k` yields a nonzero
two-valued `θ`-eigenvector `twoValuedIndicator C (β 0) (γ 1) = β 0 • χ_C - γ 1 • χ_{V \ C}` with
`0 < β 0` and `0 < γ 1`. -/
theorem IsCompletelyRegularCode.twoValuedIndicator_mulVec_of_radius_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {k : ℕ}
    (hreg : ∀ x : V, (G.neighborSet x).ncard = k)
    {C : Set V} {α β γ : Fin 2 → ℕ}
    (hC : G.IsCompletelyRegularCode C 1 α β γ)
    {θ : ℝ} (hθ_root : (IsCompletelyRegularCode.intersectionMatrix α β γ).charpoly.IsRoot θ)
    (hθ_ne : θ ≠ (k : ℝ)) :
    0 < β 0 ∧ 0 < γ 1 ∧
      twoValuedIndicator C (β 0 : ℝ) (γ 1 : ℝ) ≠ 0 ∧
      G.adjMatrix ℝ *ᵥ twoValuedIndicator C (β 0 : ℝ) (γ 1 : ℝ) =
        θ • twoValuedIndicator C (β 0 : ℝ) (γ 1 : ℝ) := by
  obtain ⟨hβ_pos, hγ_pos, hθ_eq, hα0, hα1⟩ :=
    hC.eigenvalue_of_radius_one hG hreg hθ_root hθ_ne
  refine ⟨hβ_pos, hγ_pos, ?_, ?_⟩
  · intro h0
    obtain ⟨c, hc⟩ := hC.nonempty
    have hc0 : twoValuedIndicator C (β 0 : ℝ) (γ 1 : ℝ) c = 0 := congrFun h0 c
    classical
    rw [twoValuedIndicator_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hc h)] at hc0
    exact (Nat.cast_pos.mpr hβ_pos).ne' hc0
  · rw [twoValuedIndicator_eq_comp_shellMap hC, hC.isEquitablePartition.mulVec_comp]
    ext x
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    let M : Matrix (Fin 2) (Fin 2) ℝ := IsCompletelyRegularCode.intersectionMatrix α β γ
    have hm00 : M 0 0 = (k : ℝ) - (β 0 : ℝ) := by
      simp [M, IsCompletelyRegularCode.intersectionMatrix_apply, hα0]
    have hm01 : M 0 1 = (β 0 : ℝ) := by
      simp [M, IsCompletelyRegularCode.intersectionMatrix_apply]
    have hm10 : M 1 0 = (γ 1 : ℝ) := by
      simp [M, IsCompletelyRegularCode.intersectionMatrix_apply]
    have hm11 : M 1 1 = (k : ℝ) - (γ 1 : ℝ) := by
      simp [M, IsCompletelyRegularCode.intersectionMatrix_apply, hα1]
    have hmul : M *ᵥ (![(β 0 : ℝ), -(γ 1 : ℝ)]) = θ • (![(β 0 : ℝ), -(γ 1 : ℝ)]) := by
      rw [matrix_fin_two_mulVec M (β 0 : ℝ) (-(γ 1 : ℝ)), hm00, hm01, hm10, hm11, hθ_eq]
      ext i
      fin_cases i <;> simp <;> ring
    have hmul_x := congrFun hmul (hC.shellMap x)
    simpa only [M, Pi.smul_apply, smul_eq_mul] using hmul_x

/-- **Converse two-valued eigenvector correspondence**: if `u : V → ℝ` is a nonzero two-valued
`θ`-eigenvector of a connected `k`-regular graph taking only values `a` and `-b` (`a ≠ -b`),
then necessarily `a ≠ 0`, `b ≠ 0`, `0 < a / b`, `θ ≠ k`, and `C = {x : V | u x = a}` is a `ρ = 1`
completely regular code with eigenvalue `θ` whose parameters satisfy
`(β 0 : ℝ) * b = (γ 1 : ℝ) * a`. -/
theorem exists_isCompletelyRegularCode_of_two_valued_eigenvector [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {k : ℕ}
    (hreg : ∀ x : V, (G.neighborSet x).ncard = k)
    {θ : ℝ} {u : V → ℝ} (hu_eig : G.adjMatrix ℝ *ᵥ u = θ • u)
    {a b : ℝ} (hab : a ≠ -b) (hvals : ∀ x : V, u x = a ∨ u x = -b)
    (ha_ex : ∃ x : V, u x = a) (hb_ex : ∃ x : V, u x = -b) :
    θ ≠ (k : ℝ) ∧ 0 < a / b ∧
      ∃ (α β γ : Fin 2 → ℕ),
        G.IsCompletelyRegularCode {x : V | u x = a} 1 α β γ ∧
        (IsCompletelyRegularCode.intersectionMatrix α β γ).charpoly.IsRoot θ ∧
        0 < β 0 ∧ 0 < γ 1 ∧ (β 0 : ℝ) * b = (γ 1 : ℝ) * a := by
  classical
  let C : Set V := {x : V | u x = a}
  have hC_ne : C.Nonempty := ha_ex
  have hCc_ne : Cᶜ.Nonempty := by
    obtain ⟨y, hy⟩ := hb_ex
    refine ⟨y, fun hyC ↦ ?_⟩
    exact hab (hyC.symm.trans hy)
  have hu_eq_ind : u = twoValuedIndicator C a b := by
    ext x
    rw [twoValuedIndicator_apply]
    by_cases hx : x ∈ C
    · simp [hx, show u x = a from hx]
    · simp [hx, (hvals x).resolve_left hx]
  have hsum_deg : ∀ x : V,
      ((G.neighborSet x ∩ C).ncard : ℝ) + ((G.neighborSet x ∩ Cᶜ).ncard : ℝ) = (k : ℝ) :=
    fun x ↦ by exact_mod_cast (ncard_neighborSet_inter_add_compl G C x).trans (hreg x)
  have hθ_ne : θ ≠ (k : ℝ) := by
    intro hθk
    subst hθk
    have hmax_adj : ∀ x : V, (∀ y : V, G.Adj x y → u y ≤ u x) → ∀ y : V, G.Adj x y → u y = u x := by
      intro x hxle y hxy
      have hsum : ∑ z ∈ G.neighborFinset x, u z = (k : ℝ) * u x := by
        have hx_eq := congrFun hu_eig x
        simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Pi.smul_apply, smul_eq_mul] at hx_eq
        rw [← hx_eq]
        have hterm : ∀ z : V, (if G.Adj x z then (1 : ℝ) else 0) * u z =
            if z ∈ G.neighborFinset x then u z else 0 := fun z ↦ by
          by_cases h : G.Adj x z <;> simp [mem_neighborFinset, h]
        simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
      have hcard : (G.neighborFinset x).card = k := by
        rw [G.card_neighborFinset_eq_degree, ← ncard_neighborSet, hreg x]
      have hdiff : ∑ z ∈ G.neighborFinset x, (u x - u z) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hsum, sub_self]
      have hnonneg : ∀ z ∈ G.neighborFinset x, 0 ≤ u x - u z := fun z hz ↦
        sub_nonneg.mpr (hxle z ((G.mem_neighborFinset x z).mp hz))
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff y
        ((G.mem_neighborFinset x y).mpr hxy)
      linarith
    obtain ⟨x, hxC, y, hyC, hxy⟩ := exists_adj_across_cut_of_connected hG hC_ne hCc_ne
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hy_max : ∀ z : V, G.Adj y z → u z ≤ u y := fun z _ ↦ by
        have hyb : u y = -b := (hvals y).resolve_left hyC
        rw [hyb]
        rcases hvals z with hz | hz <;> linarith
      have hx_eq := hmax_adj y hy_max x hxy.symm
      have hyb : u y = -b := (hvals y).resolve_left hyC
      have hxa : u x = a := hxC
      exact hab (hxa.symm.trans (hx_eq.trans hyb))
    · have hx_max : ∀ z : V, G.Adj x z → u z ≤ u x := fun z _ ↦ by
        have hxa : u x = a := hxC
        rw [hxa]
        rcases hvals z with hz | hz <;> linarith
      have hy_eq := hmax_adj x hx_max y hxy
      exact hyC (hy_eq.trans hxC)
  have hθ_lt : θ < (k : ℝ) := by
    have hle : |θ| ≤ G.adjSpectralRadius := by
      have hu_ne : u ≠ 0 := by
        intro h0
        obtain ⟨x, hx⟩ := ha_ex
        obtain ⟨y, hy⟩ := hb_ex
        rw [h0] at hx hy
        exact hab (hx.symm.trans hy)
      simpa [adjSpectralRadius_def] using
        Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hu_ne hu_eig
    have hrad : G.adjSpectralRadius = (k : ℝ) := by
      have hpos : (∀ x : V, 0 < (Function.const V (1 : ℝ)) x) := fun _ ↦ zero_lt_one
      have heig1 :
          G.adjMatrix ℝ *ᵥ Function.const V (1 : ℝ) = (k : ℝ) • Function.const V (1 : ℝ) := by
        ext x
        simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Function.const_apply, mul_one,
          Pi.smul_apply, smul_eq_mul]
        have hterm : ∀ y : V, (if G.Adj x y then (1 : ℝ) else 0) =
            if y ∈ G.neighborSet x then 1 else 0 := fun y ↦ by
          by_cases h : G.Adj x y <;> simp [h]
        simp_rw [hterm, Finset.sum_boole, ← Set.ncard_coe_finset]
        have hset : ((Finset.univ.filter (· ∈ G.neighborSet x) : Finset V) : Set V) =
            G.neighborSet x := by ext y; simp
        rw [hset, hreg x]
      have : Nonempty V := hG.nonempty
      rw [adjSpectralRadius_def]
      exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul (fun i j ↦ by
        by_cases h : G.Adj i j <;> simp [adjMatrix_apply, h]) hpos heig1
    rw [hrad] at hle
    exact lt_of_le_of_ne (le_trans (le_abs_self θ) hle) hθ_ne
  have hk_sub_θ : 0 < (k : ℝ) - θ := sub_pos.mpr hθ_lt
  have ha_eq : ∀ x ∈ C, ((G.neighborSet x ∩ Cᶜ).ncard : ℝ) * (a + b) = ((k : ℝ) - θ) * a := by
    intro x hxC
    have heig_x := congrFun hu_eig x
    rw [hu_eq_ind, adjMatrix_mulVec_twoValued_apply C a b x, Pi.smul_apply, smul_eq_mul,
      twoValuedIndicator_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hxC h)] at heig_x
    have hd := hsum_deg x
    linear_combination -heig_x + a * hd
  have hb_eq : ∀ x ∈ Cᶜ, ((G.neighborSet x ∩ C).ncard : ℝ) * (a + b) = ((k : ℝ) - θ) * b := by
    intro x hxCc
    have heig_x := congrFun hu_eig x
    rw [hu_eq_ind, adjMatrix_mulVec_twoValued_apply C a b x, Pi.smul_apply, smul_eq_mul,
      twoValuedIndicator_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hxCc)] at heig_x
    have hd := hsum_deg x
    linear_combination heig_x + b * hd
  obtain ⟨u₀, hu₀, v₀, hv₀, huv₀⟩ := exists_adj_across_cut_of_connected hG hC_ne hCc_ne
  have hβ_pos_ex : 0 < (G.neighborSet u₀ ∩ Cᶜ).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨v₀, huv₀, hv₀⟩
  have hγ_pos_ex : 0 < (G.neighborSet v₀ ∩ C).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨u₀, huv₀.symm, hu₀⟩
  have hadd_ne : a + b ≠ 0 := fun h0 ↦ hab (by linarith)
  have ha_ne : a ≠ 0 := by
    intro ha0
    have h0 := ha_eq u₀ hu₀
    rw [ha0, mul_zero] at h0
    rcases mul_eq_zero.mp h0 with hcard0 | hab0
    · exact (Nat.cast_pos.mpr hβ_pos_ex).ne' hcard0
    · exact hadd_ne (by linarith)
  have hb_ne : b ≠ 0 := by
    intro hb0
    have h0 := hb_eq v₀ hv₀
    rw [hb0, mul_zero] at h0
    rcases mul_eq_zero.mp h0 with hcard0 | hab0
    · exact (Nat.cast_pos.mpr hγ_pos_ex).ne' hcard0
    · exact hadd_ne (by linarith)
  let β₀ : ℕ := (G.neighborSet u₀ ∩ Cᶜ).ncard
  let γ₁ : ℕ := (G.neighborSet v₀ ∩ C).ncard
  have hβ_eq_all : ∀ x ∈ C, (G.neighborSet x ∩ Cᶜ).ncard = β₀ := fun x hxC ↦ by
    have h1 := ha_eq x hxC
    have h2 := ha_eq u₀ hu₀
    have hmul : ((G.neighborSet x ∩ Cᶜ).ncard : ℝ) * (a + b) = (β₀ : ℝ) * (a + b) :=
      h1.trans h2.symm
    exact Nat.cast_injective (mul_right_cancel₀ hadd_ne hmul)
  have hγ_eq_all : ∀ x ∈ Cᶜ, (G.neighborSet x ∩ C).ncard = γ₁ := fun x hxCc ↦ by
    have h1 := hb_eq x hxCc
    have h2 := hb_eq v₀ hv₀
    have hmul : ((G.neighborSet x ∩ C).ncard : ℝ) * (a + b) = (γ₁ : ℝ) * (a + b) :=
      h1.trans h2.symm
    exact Nat.cast_injective (mul_right_cancel₀ hadd_ne hmul)
  have hdiv_pos : 0 < a / b := by
    have ha' : (β₀ : ℝ) * (a + b) = ((k : ℝ) - θ) * a := ha_eq u₀ hu₀
    have hb' : (γ₁ : ℝ) * (a + b) = ((k : ℝ) - θ) * b := hb_eq v₀ hv₀
    have hratio : a * (γ₁ : ℝ) = b * (β₀ : ℝ) := by
      have hmul' : ((k : ℝ) - θ) * (a * (γ₁ : ℝ)) = ((k : ℝ) - θ) * (b * (β₀ : ℝ)) := by
        linear_combination -(γ₁ : ℝ) * ha' + (β₀ : ℝ) * hb'
      exact mul_left_cancel₀ hk_sub_θ.ne' hmul'
    have hmul_pos : 0 < a * b := by
      have hγ_posR : (0 : ℝ) < (γ₁ : ℝ) := Nat.cast_pos.mpr hγ_pos_ex
      have hβ_posR : (0 : ℝ) < (β₀ : ℝ) := Nat.cast_pos.mpr hβ_pos_ex
      have hsq : a * b * (γ₁ : ℝ) = b ^ 2 * (β₀ : ℝ) := by linear_combination b * hratio
      have hrhs : 0 < b ^ 2 * (β₀ : ℝ) := mul_pos (sq_pos_of_ne_zero hb_ne) hβ_posR
      rw [← hsq] at hrhs
      exact pos_of_mul_pos_left hrhs hγ_posR.le
    rw [show a / b = (a * b) / b ^ 2 by field_simp [hb_ne]]
    exact div_pos hmul_pos (sq_pos_of_ne_zero hb_ne)
  have hcodeDist_le : ∀ x : V, G.codeDist C x ≤ (1 : ℕ∞) := by
    intro x
    by_cases hx : x ∈ C
    · exact (codeDist_eq_zero_iff.mpr hx).le.trans (by simp)
    · have hx_pos : 0 < (G.neighborSet x ∩ C).ncard := (hγ_eq_all x hx).symm ▸ hγ_pos_ex
      obtain ⟨y, hy1, hy2⟩ := (Set.ncard_pos (Set.toFinite _)).mp hx_pos
      have h1 : G.codeDist C x ≤ G.codeDist C y + 1 := codeDist_le_add_one_of_adj hy1
      have h0 : G.codeDist C y = 0 := codeDist_eq_zero_iff.mpr hy2
      rwa [h0, zero_add] at h1
  have hshell1 : G.codeShell C 1 = Cᶜ := by
    ext x
    rw [mem_codeShell, Set.mem_compl_iff, ← codeDist_eq_zero_iff (G := G)]
    have hle := hcodeDist_le x
    have hne : G.codeDist C x ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hne
    have hm1 : m ≤ 1 := by rw [← hm] at hle; exact_mod_cast hle
    rw [← hm]
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> simp
  have hex1 : ∃ x : V, G.codeDist C x = (1 : ℕ∞) := by
    obtain ⟨y, hy⟩ := hCc_ne
    refine ⟨y, ?_⟩
    change y ∈ G.codeShell C 1
    rw [hshell1]
    exact hy
  have hβ_le : β₀ ≤ k := by
    rw [← hreg u₀]
    exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
  have hγ_le : γ₁ ≤ k := by
    rw [← hreg v₀]
    exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
  let α : Fin 2 → ℕ := ![k - β₀, k - γ₁]
  let β : Fin 2 → ℕ := ![β₀, 0]
  let γ : Fin 2 → ℕ := ![0, γ₁]
  have hCRC : G.IsCompletelyRegularCode C 1 α β γ := by
    refine ⟨hC_ne, hcodeDist_le, hex1, ?_, ?_, rfl, ?_⟩
    · intro i x hx
      fin_cases i
      · have hxC : x ∈ C := codeDist_eq_zero_iff.mp hx
        rw [codeShell_zero]
        have hsum := ncard_neighborSet_inter_add_compl G C x
        rw [hreg x, hβ_eq_all x hxC] at hsum
        simp [α]; omega
      · have hxCc : x ∈ Cᶜ := hshell1 ▸ hx
        rw [hshell1]
        have hsum := ncard_neighborSet_inter_add_compl G C x
        rw [hreg x, hγ_eq_all x hxCc] at hsum
        simp [α]; omega
    · intro i x hx
      fin_cases i
      · have hxC : x ∈ C := codeDist_eq_zero_iff.mp hx
        rw [hshell1, hβ_eq_all x hxC]; rfl
      · dsimp only
        have hemp : G.neighborSet x ∩ G.codeShell C 2 = ∅ := by
          ext y
          simp only [Set.mem_inter_iff, mem_codeShell, Set.mem_empty_iff_false, iff_false, not_and]
          intro _ hy2
          have hle := hcodeDist_le y
          rw [hy2] at hle
          have : 2 ≤ 1 := by exact_mod_cast hle
          omega
        change (G.neighborSet x ∩ G.codeShell C (1 + 1)).ncard = β 1
        rw [show (1 + 1 : ℕ) = 2 from rfl, hemp, Set.ncard_empty]; rfl
    · intro i hi x hx
      fin_cases i
      · simp at hi
      · dsimp only
        have hxCc : x ∈ Cᶜ := hshell1 ▸ hx
        change (G.neighborSet x ∩ G.codeShell C (1 - 1)).ncard = γ 1
        rw [show (1 - 1 : ℕ) = 0 from rfl, codeShell_zero, hγ_eq_all x hxCc]; rfl
  have hratio_eq : (β₀ : ℝ) * b = (γ₁ : ℝ) * a := by
    have ha' : (β₀ : ℝ) * (a + b) = ((k : ℝ) - θ) * a := ha_eq u₀ hu₀
    have hb' : (γ₁ : ℝ) * (a + b) = ((k : ℝ) - θ) * b := hb_eq v₀ hv₀
    have hmul : ((k : ℝ) - θ) * ((β₀ : ℝ) * b) = ((k : ℝ) - θ) * ((γ₁ : ℝ) * a) := by
      linear_combination (γ₁ : ℝ) * ha' - (β₀ : ℝ) * hb'
    exact mul_left_cancel₀ hk_sub_θ.ne' hmul
  have hθ_sum : θ = (k : ℝ) - (β₀ : ℝ) - (γ₁ : ℝ) := by
    have ha_re : ((k : ℝ) - θ) * a = (β₀ : ℝ) * (a + b) := (ha_eq u₀ hu₀).symm
    have hb_re : ((k : ℝ) - θ) * b = (γ₁ : ℝ) * (a + b) := (hb_eq v₀ hv₀).symm
    have hmul : (a + b) * ((k : ℝ) - (β₀ : ℝ) - (γ₁ : ℝ) - θ) = 0 := by
      linear_combination ha_re + hb_re
    have h0 := (mul_eq_zero.mp hmul).resolve_left hadd_ne
    linarith
  have hroot : (IsCompletelyRegularCode.intersectionMatrix α β γ).charpoly.IsRoot θ := by
    rw [Polynomial.IsRoot.def]
    let M : Matrix (Fin 2) (Fin 2) ℝ := IsCompletelyRegularCode.intersectionMatrix α β γ
    have hM00 : M 0 0 = (k : ℝ) - (β₀ : ℝ) := by
      simp [M, IsCompletelyRegularCode.intersectionMatrix_apply, α, Nat.cast_sub hβ_le]
    have hM11 : M 1 1 = (k : ℝ) - (γ₁ : ℝ) := by
      simp [M, IsCompletelyRegularCode.intersectionMatrix_apply, α, Nat.cast_sub hγ_le]
    have hM01 : M 0 1 = (β₀ : ℝ) := by simp [M, IsCompletelyRegularCode.intersectionMatrix_apply, β]
    have hM10 : M 1 0 = (γ₁ : ℝ) := by simp [M, IsCompletelyRegularCode.intersectionMatrix_apply, γ]
    change M.charpoly.eval θ = 0
    rw [charpoly_fin_two_eval M θ, hM00, hM11, hM01, hM10, hθ_sum]
    ring
  exact ⟨hθ_ne, hdiv_pos, α, β, γ, hCRC, hroot, hβ_pos_ex, hγ_pos_ex, hratio_eq⟩

/-- **Symmetric `{±1}`-eigenvector characterization (`θ ≠ k`)**: in a connected `k`-regular
graph, there exists a `{±1}`-valued `θ`-eigenvector if and only if there exists a `ρ = 1`
completely regular code `C` with symmetric intersection array `β 0 = γ 1` (`0 < β 0`) and
eigenvalue `θ`. -/
theorem exists_pm_one_eigenvector_iff_isCompletelyRegularCode_symm [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {k : ℕ}
    (hreg : ∀ x : V, (G.neighborSet x).ncard = k) {θ : ℝ} (hθ : θ ≠ (k : ℝ)) :
    (∃ u : V → ℝ, (∀ x : V, u x = 1 ∨ u x = -1) ∧ G.adjMatrix ℝ *ᵥ u = θ • u) ↔
      ∃ (C : Set V) (α β γ : Fin 2 → ℕ),
        G.IsCompletelyRegularCode C 1 α β γ ∧ β 0 = γ 1 ∧
          (IsCompletelyRegularCode.intersectionMatrix α β γ).charpoly.IsRoot θ := by
  constructor
  · rintro ⟨u, hpm, hu_eig⟩
    have ha_ex : ∃ x : V, u x = 1 := by
      by_contra hno
      push Not at hno
      have hall : ∀ x : V, u x = -1 := fun x ↦ (hpm x).resolve_left (hno x)
      have hu_eig' : G.adjMatrix ℝ *ᵥ (Function.const V (-1 : ℝ)) =
          θ • (Function.const V (-1 : ℝ)) := by
        simpa only [show u = Function.const V (-1 : ℝ) from funext hall] using hu_eig
      obtain ⟨x₀⟩ := hG.nonempty
      have heig_x := congrFun hu_eig' x₀
      simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Function.const_apply, Pi.smul_apply,
        smul_eq_mul] at heig_x
      have hsum : (∑ y : V, (if G.Adj x₀ y then (1 : ℝ) else 0) * (-1 : ℝ)) = -(k : ℝ) := by
        have hterm : ∀ y : V, (if G.Adj x₀ y then (1 : ℝ) else 0) * (-1 : ℝ) =
            if y ∈ G.neighborSet x₀ then -1 else 0 := fun y ↦ by
          by_cases h : G.Adj x₀ y <;> simp [h]
        simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, ← Set.ncard_coe_finset]
        have hset : ((Finset.univ.filter (· ∈ G.neighborSet x₀) : Finset V) : Set V) =
            G.neighborSet x₀ := by ext y; simp
        rw [hset, hreg x₀]; ring
      rw [hsum] at heig_x
      exact hθ (by linarith)
    have hb_ex : ∃ x : V, u x = -1 := by
      by_contra hno
      push Not at hno
      have hall : ∀ x : V, u x = 1 := fun x ↦ (hpm x).resolve_right (hno x)
      have hu_eig' : G.adjMatrix ℝ *ᵥ (Function.const V (1 : ℝ)) =
          θ • (Function.const V (1 : ℝ)) := by
        simpa only [show u = Function.const V (1 : ℝ) from funext hall] using hu_eig
      obtain ⟨x₀⟩ := hG.nonempty
      have heig_x := congrFun hu_eig' x₀
      simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Function.const_apply, Pi.smul_apply,
        smul_eq_mul, mul_one] at heig_x
      have hsum : (∑ y : V, if G.Adj x₀ y then (1 : ℝ) else 0) = (k : ℝ) := by
        have hterm : ∀ y : V, (if G.Adj x₀ y then (1 : ℝ) else 0) =
            if y ∈ G.neighborSet x₀ then 1 else 0 := fun y ↦ by
          by_cases h : G.Adj x₀ y <;> simp [h]
        simp_rw [hterm, Finset.sum_boole, ← Set.ncard_coe_finset]
        have hset : ((Finset.univ.filter (· ∈ G.neighborSet x₀) : Finset V) : Set V) =
            G.neighborSet x₀ := by ext y; simp
        rw [hset, hreg x₀]
      rw [hsum] at heig_x
      exact hθ heig_x.symm
    obtain ⟨_, _, α, β, γ, hCRC, hroot, _, _, hratio⟩ :=
      exists_isCompletelyRegularCode_of_two_valued_eigenvector hG hreg hu_eig
        (by norm_num : (1 : ℝ) ≠ -1) hpm ha_ex hb_ex
    refine ⟨{x : V | u x = 1}, α, β, γ, hCRC, ?_, hroot⟩
    have hcast : (β 0 : ℝ) = (γ 1 : ℝ) := by linarith
    exact Nat.cast_injective hcast
  · rintro ⟨C, α, β, γ, hCRC, hsymm, hroot⟩
    obtain ⟨hβ_pos, _, _, hu_eig⟩ := hCRC.twoValuedIndicator_mulVec_of_radius_one hG hreg hroot hθ
    have hβ_ne : (β 0 : ℝ) ≠ 0 := (Nat.cast_pos.mpr hβ_pos).ne'
    let u : V → ℝ := (β 0 : ℝ)⁻¹ • twoValuedIndicator C (β 0 : ℝ) (γ 1 : ℝ)
    refine ⟨u, fun x ↦ ?_, ?_⟩
    · classical
      simp only [u, Pi.smul_apply, smul_eq_mul, twoValuedIndicator_apply]
      by_cases hx : x ∈ C
      · left; simp [hx, inv_mul_cancel₀ hβ_ne]
      · right
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), ← hsymm, mul_neg, inv_mul_cancel₀ hβ_ne]
    · simp only [u]
      rw [Matrix.mulVec_smul, hu_eig, smul_comm]

end RadiusOneAndTwoValued

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `K_4` and `θ = k` Sharpness -/

section Witnesses

private lemma top_fin_four_connected : (⊤ : SimpleGraph (Fin 4)).Connected := by
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.refl u
  · exact (show (⊤ : SimpleGraph (Fin 4)).Adj u v from huv).reachable

private lemma top_fin_four_regular (x : Fin 4) :
    ((⊤ : SimpleGraph (Fin 4)).neighborSet x).ncard = 3 := by
  have hcoe : (⊤ : SimpleGraph (Fin 4)).neighborSet x =
      ((Finset.univ.erase x : Finset (Fin 4)) : Set (Fin 4)) := by
    ext y; simp [ne_comm]
  rw [hcoe, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ x),
    Finset.card_univ, Fintype.card_fin]

/-- Positive `[Nontrivial]` witness on `K_4`: `{0}` is a `ρ = 1` completely regular code with
intersection array `{3; 1}` and eigenvalue `-1`. -/
theorem top_fin_four_singleton_isCompletelyRegularCode :
    ∃ (α β γ : Fin 2 → ℕ),
      (⊤ : SimpleGraph (Fin 4)).IsCompletelyRegularCode {(0 : Fin 4)} 1 α β γ ∧
      β 0 = 3 ∧ γ 1 = 1 ∧
      (IsCompletelyRegularCode.intersectionMatrix α β γ).charpoly.IsRoot (-1 : ℝ) := by
  let C : Set (Fin 4) := {(0 : Fin 4)}
  have hdist : ∀ x : Fin 4,
      (⊤ : SimpleGraph (Fin 4)).codeDist C x = if x = 0 then (0 : ℕ∞) else 1 := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; simp [C]
    · simp only [hx, ↓reduceIte]
      have hle : (⊤ : SimpleGraph (Fin 4)).codeDist C x ≤ 1 := by
        calc (⊤ : SimpleGraph (Fin 4)).codeDist C x ≤ (⊤ : SimpleGraph (Fin 4)).edist x 0 :=
              iInf₂_le 0 (by simp [C])
          _ = 1 := edist_eq_one_iff_adj.mpr hx
      have hge : (1 : ℕ∞) ≤ (⊤ : SimpleGraph (Fin 4)).codeDist C x := by
        rw [codeDist_def]
        refine le_iInf fun c ↦ le_iInf fun hc ↦ ?_
        have hc0 : c = 0 := hc
        subst hc0
        rw [edist_eq_one_iff_adj.mpr hx]
      exact le_antisymm hle hge
  have hsh0 : (⊤ : SimpleGraph (Fin 4)).codeShell C 0 = {0} := codeShell_zero _ _
  have hsh1 : (⊤ : SimpleGraph (Fin 4)).codeShell C 1 = {1, 2, 3} := by
    ext x; simp only [mem_codeShell, hdist, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hsh2 : (⊤ : SimpleGraph (Fin 4)).codeShell C 2 = ∅ := by
    ext x; simp only [mem_codeShell, hdist, Set.mem_empty_iff_false, iff_false]
    fin_cases x <;> decide
  refine ⟨![0, 2], ![3, 0], ![0, 1], ⟨⟨0, rfl⟩, fun x ↦ by rw [hdist]; split_ifs <;> simp,
    ⟨1, by rw [hdist]; decide⟩, ?_, ?_, rfl, ?_⟩, rfl, rfl, ?_⟩
  · intro i x hx
    fin_cases i
    · have hx0 : x = 0 := by rwa [hsh0] at hx
      subst hx0
      rw [hsh0]
      have hemp : (⊤ : SimpleGraph (Fin 4)).neighborSet 0 ∩ {0} = ∅ := by ext y; simp
      rw [hemp, Set.ncard_empty]; rfl
    · have hx1 : x = 1 ∨ x = 2 ∨ x = 3 := by
        have := hsh1 ▸ hx; simpa using this
      rw [hsh1]
      rcases hx1 with rfl | rfl | rfl
      · have hset : (⊤ : SimpleGraph (Fin 4)).neighborSet 1 ∩ {1, 2, 3} =
            (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
          ext y; fin_cases y <;> decide
        rw [hset, Set.ncard_coe_finset]; decide
      · have hset : (⊤ : SimpleGraph (Fin 4)).neighborSet 2 ∩ {1, 2, 3} =
            (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
          ext y; fin_cases y <;> decide
        rw [hset, Set.ncard_coe_finset]; decide
      · have hset : (⊤ : SimpleGraph (Fin 4)).neighborSet 3 ∩ {1, 2, 3} =
            (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
          ext y; fin_cases y <;> decide
        rw [hset, Set.ncard_coe_finset]; decide
  · intro i x hx
    fin_cases i
    · have hx0 : x = 0 := by rwa [hsh0] at hx
      subst hx0
      rw [hsh1]
      have hset : (⊤ : SimpleGraph (Fin 4)).neighborSet 0 ∩ {1, 2, 3} =
          (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
        ext y; fin_cases y <;> decide
      rw [hset, Set.ncard_coe_finset]; decide
    · dsimp only
      change ((⊤ : SimpleGraph (Fin 4)).neighborSet x ∩
        (⊤ : SimpleGraph (Fin 4)).codeShell {0} (1 + 1)).ncard = ![3, 0] 1
      rw [show (1 + 1 : ℕ) = 2 from rfl, hsh2, Set.inter_empty, Set.ncard_empty]; rfl
  · intro i hi x hx
    fin_cases i
    · simp at hi
    · dsimp only
      have hx1 : x = 1 ∨ x = 2 ∨ x = 3 := by
        have := hsh1 ▸ hx; simpa using this
      change ((⊤ : SimpleGraph (Fin 4)).neighborSet x ∩
        (⊤ : SimpleGraph (Fin 4)).codeShell {0} (1 - 1)).ncard = ![0, 1] 1
      rw [show (1 - 1 : ℕ) = 0 from rfl, hsh0]
      rcases hx1 with rfl | rfl | rfl
      · have hset : (⊤ : SimpleGraph (Fin 4)).neighborSet 1 ∩ {0} = {0} := by
          ext y; fin_cases y <;> decide
        rw [hset, Set.ncard_singleton]; rfl
      · have hset : (⊤ : SimpleGraph (Fin 4)).neighborSet 2 ∩ {0} = {0} := by
          ext y; fin_cases y <;> decide
        rw [hset, Set.ncard_singleton]; rfl
      · have hset : (⊤ : SimpleGraph (Fin 4)).neighborSet 3 ∩ {0} = {0} := by
          ext y; fin_cases y <;> decide
        rw [hset, Set.ncard_singleton]; rfl
  · rw [Polynomial.IsRoot.def]
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      IsCompletelyRegularCode.intersectionMatrix ![0, 2] ![3, 0] ![0, 1]
    have hM00 : M 0 0 = 0 := by simp [M, IsCompletelyRegularCode.intersectionMatrix_apply]
    have hM11 : M 1 1 = 2 := by simp [M, IsCompletelyRegularCode.intersectionMatrix_apply]
    have hM01 : M 0 1 = 3 := by simp [M, IsCompletelyRegularCode.intersectionMatrix_apply]
    have hM10 : M 1 0 = 1 := by simp [M, IsCompletelyRegularCode.intersectionMatrix_apply]
    change M.charpoly.eval (-1 : ℝ) = 0
    rw [charpoly_fin_two_eval M (-1 : ℝ), hM00, hM11, hM01, hM10]
    norm_num

/-- Positive `[Nontrivial]` witness on `K_4`: `{0, 1}` is a `ρ = 1` completely regular code with
symmetric intersection array `{2; 2}` and eigenvalue `-1`, yielding a `{±1}`-valued
`(-1)`-eigenvector. -/
theorem top_fin_four_pair_isCompletelyRegularCode :
    ∃ (α β γ : Fin 2 → ℕ),
      (⊤ : SimpleGraph (Fin 4)).IsCompletelyRegularCode {(0 : Fin 4), 1} 1 α β γ ∧
      β 0 = 2 ∧ γ 1 = 2 ∧
      (IsCompletelyRegularCode.intersectionMatrix α β γ).charpoly.IsRoot (-1 : ℝ) ∧
      ∃ u : Fin 4 → ℝ, (∀ x : Fin 4, u x = 1 ∨ u x = -1) ∧
        (⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ *ᵥ u = (-1 : ℝ) • u := by
  let C : Set (Fin 4) := {(0 : Fin 4), 1}
  have hdist : ∀ x : Fin 4,
      (⊤ : SimpleGraph (Fin 4)).codeDist C x = if x = 0 ∨ x = 1 then (0 : ℕ∞) else 1 := fun x ↦ by
    by_cases hx : x = 0 ∨ x = 1
    · have hxC : x ∈ C := by simpa [C] using hx
      simp [hx, codeDist_eq_zero_iff.mpr hxC]
    · simp only [hx, ↓reduceIte]
      have hle : (⊤ : SimpleGraph (Fin 4)).codeDist C x ≤ 1 := by
        have hx0 : x ≠ 0 := fun h ↦ hx (Or.inl h)
        calc (⊤ : SimpleGraph (Fin 4)).codeDist C x ≤ (⊤ : SimpleGraph (Fin 4)).edist x 0 :=
              iInf₂_le 0 (by simp [C])
          _ = 1 := edist_eq_one_iff_adj.mpr hx0
      have hge : (1 : ℕ∞) ≤ (⊤ : SimpleGraph (Fin 4)).codeDist C x := by
        rw [codeDist_def]
        refine le_iInf fun c ↦ le_iInf fun hc ↦ ?_
        have hxc : x ≠ c := fun h ↦ by subst h; exact hx (by simpa [C] using hc)
        rw [edist_eq_one_iff_adj.mpr hxc]
      exact le_antisymm hle hge
  have hsh0 : (⊤ : SimpleGraph (Fin 4)).codeShell C 0 = {0, 1} := codeShell_zero _ _
  have hsh1 : (⊤ : SimpleGraph (Fin 4)).codeShell C 1 = {2, 3} := by
    ext x; simp only [mem_codeShell, hdist, Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases x <;> decide
  have hsh2 : (⊤ : SimpleGraph (Fin 4)).codeShell C 2 = ∅ := by
    ext x; simp only [mem_codeShell, hdist, Set.mem_empty_iff_false, iff_false]
    fin_cases x <;> decide
  let α : Fin 2 → ℕ := ![1, 1]
  let β : Fin 2 → ℕ := ![2, 0]
  let γ : Fin 2 → ℕ := ![0, 2]
  have hCRC : (⊤ : SimpleGraph (Fin 4)).IsCompletelyRegularCode C 1 α β γ := by
    refine ⟨⟨0, Or.inl rfl⟩, fun x ↦ by rw [hdist]; split_ifs <;> simp,
      ⟨2, by rw [hdist]; decide⟩, ?_, ?_, rfl, ?_⟩
    · intro i x hx
      fin_cases i
      · have hx0 : x = 0 ∨ x = 1 := by simpa [hsh0] using hx
        rw [hsh0]
        rcases hx0 with rfl | rfl
        · have hset : (⊤ : SimpleGraph (Fin 4)).neighborSet 0 ∩ {0, 1} = {1} := by
            ext y; fin_cases y <;> decide
          rw [hset, Set.ncard_singleton]; rfl
        · have hset : (⊤ : SimpleGraph (Fin 4)).neighborSet 1 ∩ {0, 1} = {0} := by
            ext y; fin_cases y <;> decide
          rw [hset, Set.ncard_singleton]; rfl
      · have hx1 : x = 2 ∨ x = 3 := by simpa [hsh1] using hx
        rw [hsh1]
        rcases hx1 with rfl | rfl
        · have hset : (⊤ : SimpleGraph (Fin 4)).neighborSet 2 ∩ {2, 3} = {3} := by
            ext y; fin_cases y <;> decide
          rw [hset, Set.ncard_singleton]; rfl
        · have hset : (⊤ : SimpleGraph (Fin 4)).neighborSet 3 ∩ {2, 3} = {2} := by
            ext y; fin_cases y <;> decide
          rw [hset, Set.ncard_singleton]; rfl
    · intro i x hx
      fin_cases i
      · have hx0 : x = 0 ∨ x = 1 := by simpa [hsh0] using hx
        rw [hsh1]
        rcases hx0 with rfl | rfl
        · have hset : (⊤ : SimpleGraph (Fin 4)).neighborSet 0 ∩ {2, 3} =
              (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
            ext y; fin_cases y <;> decide
          rw [hset, Set.ncard_coe_finset]; decide
        · have hset : (⊤ : SimpleGraph (Fin 4)).neighborSet 1 ∩ {2, 3} =
              (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
            ext y; fin_cases y <;> decide
          rw [hset, Set.ncard_coe_finset]; decide
      · dsimp only
        change ((⊤ : SimpleGraph (Fin 4)).neighborSet x ∩
          (⊤ : SimpleGraph (Fin 4)).codeShell C (1 + 1)).ncard = β 1
        rw [show (1 + 1 : ℕ) = 2 from rfl, hsh2, Set.inter_empty, Set.ncard_empty]; rfl
    · intro i hi x hx
      fin_cases i
      · simp at hi
      · dsimp only
        have hx1 : x = 2 ∨ x = 3 := by simpa [hsh1] using hx
        change ((⊤ : SimpleGraph (Fin 4)).neighborSet x ∩
          (⊤ : SimpleGraph (Fin 4)).codeShell C (1 - 1)).ncard = γ 1
        rw [show (1 - 1 : ℕ) = 0 from rfl, hsh0]
        rcases hx1 with rfl | rfl
        · have hset : (⊤ : SimpleGraph (Fin 4)).neighborSet 2 ∩ {0, 1} =
              (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
            ext y; fin_cases y <;> decide
          rw [hset, Set.ncard_coe_finset]; decide
        · have hset : (⊤ : SimpleGraph (Fin 4)).neighborSet 3 ∩ {0, 1} =
              (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
            ext y; fin_cases y <;> decide
          rw [hset, Set.ncard_coe_finset]; decide
  have hroot : (IsCompletelyRegularCode.intersectionMatrix α β γ).charpoly.IsRoot (-1 : ℝ) := by
    rw [Polynomial.IsRoot.def]
    let M : Matrix (Fin 2) (Fin 2) ℝ := IsCompletelyRegularCode.intersectionMatrix α β γ
    have hM00 : M 0 0 = 1 := by simp [M, IsCompletelyRegularCode.intersectionMatrix_apply, α]
    have hM11 : M 1 1 = 1 := by simp [M, IsCompletelyRegularCode.intersectionMatrix_apply, α]
    have hM01 : M 0 1 = 2 := by simp [M, IsCompletelyRegularCode.intersectionMatrix_apply, β]
    have hM10 : M 1 0 = 2 := by simp [M, IsCompletelyRegularCode.intersectionMatrix_apply, γ]
    change M.charpoly.eval (-1 : ℝ) = 0
    rw [charpoly_fin_two_eval M (-1 : ℝ), hM00, hM11, hM01, hM10]
    norm_num
  have hex : ∃ u : Fin 4 → ℝ, (∀ x : Fin 4, u x = 1 ∨ u x = -1) ∧
      (⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ *ᵥ u = (-1 : ℝ) • u :=
    (exists_pm_one_eigenvector_iff_isCompletelyRegularCode_symm top_fin_four_connected
      top_fin_four_regular (by norm_num : (-1 : ℝ) ≠ (3 : ℕ))).mpr
      ⟨C, α, β, γ, hCRC, rfl, hroot⟩
  exact ⟨α, β, γ, hCRC, rfl, rfl, hroot, hex⟩

/-- Boundary sharpness at `θ = k` on `K_4`: the constant vector `(1, 1, 1, 1)` is a `{±1}`-valued
`3`-eigenvector of `K_4`, whereas any symmetric `ρ = 1` completely regular code in `K_4` satisfies
`0 < β 0` and has second eigenvalue `3 - β 0 - γ 1 < 3`. -/
theorem top_fin_four_valency_eigenvector_sharpness :
    (∃ u : Fin 4 → ℝ, (∀ x : Fin 4, u x = 1 ∨ u x = -1) ∧
      (⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ *ᵥ u = (3 : ℝ) • u) ∧
    (∀ (C : Set (Fin 4)) (α β γ : Fin 2 → ℕ),
      (⊤ : SimpleGraph (Fin 4)).IsCompletelyRegularCode C 1 α β γ → β 0 = γ 1 →
      0 < β 0 ∧ ((3 : ℝ) - (β 0 : ℝ) - (γ 1 : ℝ)) < 3) := by
  constructor
  · refine ⟨Function.const (Fin 4) (1 : ℝ), fun _ ↦ Or.inl rfl, ?_⟩
    ext x
    simp only [Matrix.mulVec, dotProduct, adjMatrix_apply, Function.const_apply, mul_one,
      Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    fin_cases x <;> norm_num
  · intro C α β γ hCRC hsymm
    have hCc : Cᶜ.Nonempty := by
      have h1 := hCRC.codeShell_nonempty top_fin_four_connected 1
      change ((⊤ : SimpleGraph (Fin 4)).codeShell C 1).Nonempty at h1
      rwa [codeShell_one_eq_compl_of_radius_one hCRC] at h1
    obtain ⟨u, hu, v, hv, huv⟩ :=
      exists_adj_across_cut_of_connected top_fin_four_connected hCRC.nonempty hCc
    have hβ_pos : 0 < β 0 := by
      have hu0 : u ∈ (⊤ : SimpleGraph (Fin 4)).codeShell C 0 := codeDist_eq_zero_iff.mpr hu
      have hv1 : v ∈ (⊤ : SimpleGraph (Fin 4)).codeShell C 1 :=
        codeDist_eq_one_of_notMem_of_radius_one hCRC hv
      rw [← hCRC.beta_spec 0 hu0]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, huv, hv1⟩
    have hβR : (0 : ℝ) < (β 0 : ℝ) := Nat.cast_pos.mpr hβ_pos
    have hγR : (0 : ℝ) < (γ 1 : ℝ) := by rw [← hsymm]; exact hβR
    exact ⟨hβ_pos, by linarith⟩

end Witnesses

end SimpleGraph

end
