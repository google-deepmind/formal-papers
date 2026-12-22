module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import PaperLib.Topology.SelectionPrinciples.BaireCardinals
public import PaperLib.Topology.SelectionPrinciples.QuasiNormal

import PaperLib.SetTheory.Descriptive.BaireCantorEmbedding
import PaperLib.Topology.Instances.CantorSpace
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Topology.Baire.Perfect

/-!
# Continuum Cardinals $\mathfrak{d}$ and $\mathrm{cov}(\mathcal{M})$ and Martin's Axiom

Building on `Cardinal.dominatingNumber` ($\mathfrak{d}$) from
`PaperLib.Topology.SelectionPrinciples.BaireCardinals`, this module develops additional
combinatorial characterizations of $\mathfrak{d}$, Martin's Axiom below a cardinal, and the covering
number of the meager ideal $\mathrm{cov}(\mathcal{M})$:

1. **Further properties of $\mathfrak{d}$ (`Cardinal.dominatingNumber`)**:
   uncountability (`Cardinal.aleph_one_le_dominatingNumber`), infinitely-often non-dominance
   witnesses (`Cardinal.exists_frequently_le_of_card_lt_dominatingNumber`,
   `Cardinal.exists_frequently_lt_of_card_lt_dominatingNumber`), van Douwen's pointwise dominance
   equality (`Cardinal.dominatingNumber_eq_sInf_forall_le`), and Blass's interval-dominance lemma
   (`Cardinal.exists_strictMono_interval_dominating`).
2. **Martin's Axiom below a cardinal (`Cardinal.MartinsAxiomBelow`)**:
   the predicate $\forall \kappa < \lambda,\; \mathrm{MA}(\kappa)$, downward monotonicity,
   unconditional validity for $\lambda \le \aleph_1$, equivalence with full $\mathrm{MA}$ at
   $\mathfrak{c}$, and validity at $\mathfrak{d}$ under $\mathrm{MA}$ or $\mathrm{CH}$.
3. **Covering number of the meager ideal $\mathrm{cov}(\mathcal{M})$ (`Cardinal.covMeager`)**:
   minimum cardinality of a meager cover of $\mathbb{R}$, dense-subspace category transfer
   (`Topology.isMeagre_subtype_iff_image_val`), Polish-space invariance across $\mathbb{R}$,
   Cantor space $\mathbb{N} \to \mathrm{Bool}$, and Baire space $\mathbb{N} \to \mathbb{N}$,
   generic filter existence on countable preorders below $\mathrm{cov}(\mathcal{M})$
   (`Order.exists_pfilter_isGeneric_of_lt_covMeager`), and the strict bound
   $\kappa < \mathrm{cov}(\mathcal{M})$ under $\mathrm{MA}(\kappa)$.

## Main declarations

- `Cardinal.bddBelow_setOf_card_isDominatingSeq`,
  `Cardinal.nonempty_setOf_card_isDominatingSeq`,
  `Cardinal.exists_frequently_le_of_card_lt_dominatingNumber`,
  `Cardinal.exists_frequently_lt_of_card_lt_dominatingNumber`,
  `Cardinal.aleph0_lt_dominatingNumber`, `Cardinal.aleph_one_le_dominatingNumber`,
  `Cardinal.dominatingNumber_eq_sInf_forall_le`,
  `Cardinal.exists_strictMono_interval_dominating`
- `Cardinal.MartinsAxiomBelow`, `Cardinal.martinsAxiomBelow_def`,
  `Cardinal.martinsAxiomBelow_iff`, `Cardinal.MartinsAxiomBelow.anti`,
  `Cardinal.martinsAxiomBelow_continuum_iff_martinsAxiomFull`,
  `Cardinal.martinsAxiomBelow_of_le_aleph_one`, `Cardinal.martinsAxiomBelow_aleph_one`,
  `Cardinal.MartinsAxiomFull.martinsAxiomBelow_dominatingNumber`,
  `Cardinal.ContinuumHypothesis.martinsAxiomBelow_dominatingNumber`
- `Topology.isMeagre_preimage_subtype_val_of_dense`, `Topology.isMeagre_subtype_iff_image_val`,
  `Cardinal.covMeager`, `Cardinal.covMeager_def`,
  `Cardinal.bddBelow_setOf_card_meagre_cover`, `Cardinal.nonempty_setOf_card_meagre_cover`,
  `Cardinal.exists_meagre_cover_card_eq_covMeager`, `Cardinal.covMeager_le_of_meagre_cover`,
  `Cardinal.lt_covMeager_iff`, `Cardinal.exists_notMem_sUnion_of_card_lt_covMeager`,
  `Cardinal.aleph0_lt_covMeager`, `Cardinal.aleph_one_le_covMeager`,
  `Cardinal.covMeager_le_continuum`, `Cardinal.covMeager_eq_sInf_cantor`,
  `Cardinal.covMeager_eq_sInf_baire`, `Cardinal.lt_covMeager_iff_cantor`,
  `Cardinal.lt_covMeager_iff_baire`
- `Order.exists_pfilter_isGeneric_of_lt_covMeager`,
  `Order.exists_pfilter_isGeneric_of_card_lt_covMeager`,
  `Cardinal.MartinsAxiom.lt_covMeager`

## References

* Leandro F. Aurichi, Maddalena Bonanzinga, Davide Giacopello, *On some topological games
  involving networks*, arXiv:2312.12052 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u

open Filter Set
open scoped Cardinal Topology

/-! ### Dense-subspace transfer for meager sets -/

namespace Topology
section DenseSubspaceMeagre
variable {X : Type*} [TopologicalSpace X]

private lemma isNowhereDense_preimage_subtype_val_of_dense {Y : Set X} (hd : Dense Y) {N : Set X}
    (hN : IsNowhereDense N) : IsNowhereDense (((↑) : Y → X) ⁻¹' N) := by
  obtain ⟨hFo, hFd⟩ := isClosed_isNowhereDense_iff_compl.mp ⟨isClosed_closure, hN.closure⟩
  have hGo : IsOpen (((↑) : Y → X) ⁻¹' (closure N)ᶜ) := hFo.preimage continuous_subtypeVal
  have hGd : Dense (((↑) : Y → X) ⁻¹' (closure N)ᶜ) := dense_iff_inter_open.mpr
    fun U' hU'o ⟨⟨y, _⟩, hyU'⟩ ↦ by
      obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.mp hU'o
      obtain ⟨z, ⟨hzU, hzFc⟩, hzY⟩ := hd.inter_open_nonempty (U ∩ (closure N)ᶜ) (hUo.inter hFo)
        (hFd.inter_open_nonempty U hUo ⟨y, hyU'⟩)
      exact ⟨⟨z, hzY⟩, hzU, hzFc⟩
  have hnd := (isClosed_compl_and_isNowhereDense_compl.mpr ⟨hGo, hGd⟩).2
  rw [← preimage_compl, compl_compl] at hnd
  exact hnd.mono (preimage_mono subset_closure)

/-- Pulling back a meager subset of `X` along the inclusion of a dense subspace `Y ⊆ X` yields a
meager subset of `Y`. -/
theorem isMeagre_preimage_subtype_val_of_dense {Y : Set X} (hd : Dense Y) {M : Set X}
    (hM : IsMeagre M) : IsMeagre (((↑) : Y → X) ⁻¹' M) := by
  obtain ⟨S, hSnd, hScnt, hsub⟩ := isMeagre_iff_countable_union_isNowhereDense.mp hM
  refine isMeagre_iff_countable_union_isNowhereDense.mpr
    ⟨(fun t ↦ ((↑) : Y → X) ⁻¹' t) '' S, ?_, hScnt.image _, fun y hy ↦ ?_⟩
  · rintro _ ⟨t, htS, rfl⟩; exact isNowhereDense_preimage_subtype_val_of_dense hd (hSnd t htS)
  · obtain ⟨t, htS, hyt⟩ := mem_sUnion.mp (hsub hy)
    exact mem_sUnion.mpr ⟨((↑) : Y → X) ⁻¹' t, ⟨t, htS, rfl⟩, hyt⟩

/-- In a dense subspace `Y ⊆ X`, a subset `M ⊆ Y` is meager in `Y` if and only if its ambient
image `Subtype.val '' M` is meager in `X`. -/
theorem isMeagre_subtype_iff_image_val {Y : Set X} (hd : Dense Y) (M : Set Y) :
    IsMeagre M ↔ IsMeagre (((↑) : Y → X) '' M) :=
  ⟨fun h ↦ h.image_val, fun h ↦
    preimage_image_eq M Subtype.val_injective ▸ isMeagre_preimage_subtype_val_of_dense hd h⟩
end DenseSubspaceMeagre
end Topology

/-! ### Dominating number $\mathfrak{d}$, van Douwen's equality, and Blass's lemma -/

namespace Cardinal

section DominatingNumber

/-- The set of cardinalities of dominating families in `ℕ → ℕ` is bounded below. -/
theorem bddBelow_setOf_card_isDominatingSeq :
    BddBelow {#D | (D : Set (ℕ → ℕ)) (_ : Topology.IsDominatingSeq D)} := OrderBot.bddBelow _

/-- The set of cardinalities of dominating families in `ℕ → ℕ` is nonempty (`Set.univ`). -/
theorem nonempty_setOf_card_isDominatingSeq :
    ({#D | (D : Set (ℕ → ℕ)) (_ : Topology.IsDominatingSeq D)} : Set Cardinal.{0}).Nonempty :=
  ⟨#(Set.univ : Set (ℕ → ℕ)), Set.univ, Topology.isDominatingSeq_univ_nat, rfl⟩

/-- Any family `D ⊆ (ℕ → ℕ)` with `#D < dominatingNumber` admits `g : ℕ → ℕ` satisfying
`f n ≤ g n` infinitely often for every `f ∈ D`. -/
theorem exists_frequently_le_of_card_lt_dominatingNumber {D : Set (ℕ → ℕ)}
    (hD : #D < dominatingNumber) : ∃ g : ℕ → ℕ, ∀ f ∈ D, ∃ᶠ n in atTop, f n ≤ g n :=
  Topology.not_isDominatingSeq_iff.mp (not_isDominatingSeq_of_card_lt_dominatingNumber hD)

/-- Any family `D ⊆ (ℕ → ℕ)` with `#D < dominatingNumber` admits `g : ℕ → ℕ` satisfying
`f n < g n` infinitely often for every `f ∈ D`. -/
theorem exists_frequently_lt_of_card_lt_dominatingNumber {D : Set (ℕ → ℕ)}
    (hD : #D < dominatingNumber) : ∃ g : ℕ → ℕ, ∀ f ∈ D, ∃ᶠ n in atTop, f n < g n := by
  obtain ⟨g₀, hg₀⟩ := exists_frequently_le_of_card_lt_dominatingNumber hD
  exact ⟨fun n ↦ g₀ n + 1, fun f hf ↦ (hg₀ f hf).mono fun _ hn ↦ Nat.lt_succ_of_le hn⟩

/-- No countable family in `ℕ → ℕ` is dominating (`ℵ₀ < dominatingNumber`). -/
theorem aleph0_lt_dominatingNumber : ℵ₀ < dominatingNumber :=
  aleph0_lt_boundingNumber.trans_le boundingNumber_le_dominatingNumber

/-- The dominating number is uncountable: `ℵ₁ ≤ dominatingNumber`. -/
theorem aleph_one_le_dominatingNumber : Cardinal.aleph 1 ≤ dominatingNumber :=
  aleph_one_le_iff.mpr aleph0_lt_dominatingNumber

/-- **van Douwen's pointwise dominance equality**: `dominatingNumber` equals the minimum cardinality
of a family `D ⊆ (ℕ → ℕ)` dominating every `g : ℕ → ℕ` at all coordinates (`∀ n, g n ≤ f n`). -/
theorem dominatingNumber_eq_sInf_forall_le :
    dominatingNumber =
      sInf {#D | (D : Set (ℕ → ℕ)) (_ : ∀ g : ℕ → ℕ, ∃ f ∈ D, ∀ n, g n ≤ f n)} := by
  let S : Set Cardinal.{0} :=
    {#D | (D : Set (ℕ → ℕ)) (_ : ∀ g : ℕ → ℕ, ∃ f ∈ D, ∀ n, g n ≤ f n)}
  have hSne : S.Nonempty := ⟨_, Set.univ, fun g ↦ ⟨g, mem_univ g, fun _ ↦ le_rfl⟩, rfl⟩
  refine le_antisymm (le_csInf hSne ?_) ?_
  · rintro _ ⟨D, hD, rfl⟩
    exact dominatingNumber_le_of_isDominatingSeq (Topology.isDominatingSeq_iff_le.mpr fun g ↦
      let ⟨f, hfD, hfg⟩ := hD g; ⟨f, hfD, Eventually.of_forall hfg⟩)
  · obtain ⟨D, hD, hcard⟩ := exists_isDominatingSeq_card_eq_dominatingNumber
    have hD_inf : ℵ₀ ≤ #D := aleph0_lt_dominatingNumber.le.trans (le_of_eq hcard.symm)
    let patch : List ℕ × D → (ℕ → ℕ) := fun p n ↦ if h : n < p.1.length then p.1[n] else p.2.val n
    have hpatch : ∀ g : ℕ → ℕ, ∃ f ∈ range patch, ∀ n, g n ≤ f n := fun g ↦ by
      obtain ⟨f, hfD, hfg⟩ := Topology.isDominatingSeq_iff_le.mp hD g
      obtain ⟨N, hN⟩ := eventually_atTop.mp hfg
      let w : List ℕ := List.ofFn (fun i : Fin N ↦ g i.val)
      refine ⟨patch (w, ⟨f, hfD⟩), mem_range_self _, fun n ↦ ?_⟩
      dsimp only [patch]; split_ifs with hn
      · simp [w]
      · exact hN n (le_of_not_gt (by simpa [w] using hn))
    have hcard_le : #(range patch) ≤ dominatingNumber := by
      calc #(range patch) ≤ #(List ℕ × D) := mk_range_le
        _ = #(List ℕ) * #D := by simp
        _ ≤ ℵ₀ * #D := mul_le_mul' mk_le_aleph0 le_rfl
        _ = dominatingNumber := (aleph0_mul_eq hD_inf).trans hcard
    exact (csInf_le (OrderBot.bddBelow S) ⟨range patch, hpatch, rfl⟩).trans hcard_le

private def monoEnv (f : ℕ → ℕ) (n : ℕ) : ℕ := (Finset.range (n + 1)).sup f

private lemma monotone_monoEnv (f : ℕ → ℕ) : Monotone (monoEnv f) :=
  fun _ _ hmn ↦ Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ hmn))

private lemma le_monoEnv (f : ℕ → ℕ) (n : ℕ) : f n ≤ monoEnv f n :=
  Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_self n))

private def strictMajorant (g₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => max (g₀ 0) 1
  | n + 1 => max (g₀ (n + 1)) (strictMajorant g₀ n + 1)

private lemma le_strictMajorant (g₀ : ℕ → ℕ) (n : ℕ) : g₀ n ≤ strictMajorant g₀ n := by
  cases n <;> exact le_max_left _ _

private lemma strictMono_strictMajorant (g₀ : ℕ → ℕ) : StrictMono (strictMajorant g₀) :=
  strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)

private lemma lt_strictMajorant (g₀ : ℕ → ℕ) (n : ℕ) : n < strictMajorant g₀ n := by
  induction n with
  | zero => exact Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  | succ n ih => exact Nat.lt_of_lt_of_le (Nat.succ_lt_succ ih) (le_max_right _ _)

/-- **Blass's interval-dominance lemma**: for every family `ℱ ⊆ (ℕ → ℕ)` with
`#ℱ < dominatingNumber`, there exists a strictly increasing sequence `u : ℕ → ℕ` with `u 0 = 0`
such that every `f ∈ ℱ` satisfies `f (u r) ≤ u (r + 1)` for infinitely many `r : ℕ`. -/
theorem exists_strictMono_interval_dominating {ℱ : Set (ℕ → ℕ)} (hℱ : #ℱ < dominatingNumber) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ u 0 = 0 ∧ ∀ f ∈ ℱ, ∃ᶠ r in atTop, f (u r) ≤ u (r + 1) := by
  let iterEnv : (ℕ → ℕ) → (ℕ → ℕ) := fun f n ↦ monoEnv f (monoEnv f n)
  obtain ⟨g₀, hg₀⟩ := exists_frequently_le_of_card_lt_dominatingNumber (mk_image_le.trans_lt hℱ)
  let g : ℕ → ℕ := strictMajorant g₀
  let u : ℕ → ℕ := fun r ↦ g^[r] 0
  have hu_succ : ∀ r, u (r + 1) = g (u r) := fun r ↦ Function.iterate_succ_apply' g r 0
  have hu_strict : StrictMono u :=
    strictMono_nat_of_lt_succ fun r ↦ hu_succ r ▸ lt_strictMajorant g₀ (u r)
  refine ⟨u, hu_strict, rfl, fun f hf ↦ ?_⟩
  have hfreq : ∃ᶠ n in atTop, monoEnv f (monoEnv f n) ≤ g n :=
    (hg₀ (iterEnv f) ⟨f, hf, rfl⟩).mono fun n hn ↦ hn.trans (le_strictMajorant g₀ n)
  rw [frequently_atTop] at hfreq ⊢
  intro R
  obtain ⟨n, hnR, hng⟩ := hfreq (u R)
  classical
  have hex : ∃ r, n < u (r + 1) := ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hu_strict.id_le _)⟩
  let r := Nat.find hex
  have hr_gt : n < u (r + 1) := Nat.find_spec hex
  have hr_le : u r ≤ n := by
    rcases eq_or_ne r 0 with hr0 | hr0
    · rw [hr0]; exact Nat.zero_le n
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr0
      have hmin := Nat.find_min hex (hk ▸ Nat.lt_succ_self k)
      rw [hk]; exact le_of_not_gt hmin
  have hRr : R ≤ r := Nat.lt_succ_iff.mp (hu_strict.lt_iff_lt.mp (hnR.trans_lt hr_gt))
  rcases le_or_gt (monoEnv f n) (u (r + 1)) with hcase | hcase
  · exact ⟨r, hRr, (le_monoEnv f (u r)).trans ((monotone_monoEnv f hr_le).trans hcase)⟩
  · refine ⟨r + 1, hRr.trans (Nat.le_succ r), ?_⟩
    calc f (u (r + 1)) ≤ monoEnv f (u (r + 1)) := le_monoEnv f (u (r + 1))
      _ ≤ monoEnv f (monoEnv f n) := monotone_monoEnv f hcase.le
      _ ≤ g (u (r + 1)) := hng.trans ((strictMono_strictMajorant g₀).monotone hr_gt.le)
      _ = u (r + 2) := (hu_succ (r + 1)).symm

end DominatingNumber

/-! ### Martin's Axiom strictly below a cardinal -/

section MartinsAxiomBelow
/-- **Martin's Axiom below `lam`**: `Cardinal.MartinsAxiom κ` holds for every `κ < lam`. -/
def MartinsAxiomBelow (lam : Cardinal.{u}) : Prop := ∀ κ : Cardinal.{u}, κ < lam → MartinsAxiom κ

theorem martinsAxiomBelow_def (lam : Cardinal.{u}) :
    MartinsAxiomBelow lam = (∀ κ : Cardinal.{u}, κ < lam → MartinsAxiom κ) := by rfl

@[simp, grind =]
theorem martinsAxiomBelow_iff {lam : Cardinal.{u}} :
    MartinsAxiomBelow lam ↔ ∀ κ : Cardinal.{u}, κ < lam → MartinsAxiom κ := by rfl

/-- Downward monotonicity of `Cardinal.MartinsAxiomBelow` in the threshold cardinal. -/
theorem MartinsAxiomBelow.anti {lam₁ lam₂ : Cardinal.{u}} (h : lam₁ ≤ lam₂)
    (hma : MartinsAxiomBelow lam₂) : MartinsAxiomBelow lam₁ := fun κ hκ ↦ hma κ (hκ.trans_le h)

/-- `MartinsAxiomBelow 𝔠` is equivalent to full Martin's Axiom `MartinsAxiomFull`. -/
theorem martinsAxiomBelow_continuum_iff_martinsAxiomFull :
    MartinsAxiomBelow (𝔠 : Cardinal.{u}) ↔ MartinsAxiomFull.{u} := by
  rw [martinsAxiomBelow_iff, martinsAxiomFull_iff]

/-- `MartinsAxiomBelow lam` holds unconditionally whenever `lam ≤ ℵ₁`. -/
theorem martinsAxiomBelow_of_le_aleph_one {lam : Cardinal.{u}} (hlam : lam ≤ Cardinal.aleph 1) :
    MartinsAxiomBelow lam := fun _ hκ ↦ martinsAxiom_of_le_aleph0 <| by
  by_contra! hlt; exact not_le_of_gt (hκ.trans_le hlam) (aleph_one_le_iff.mpr hlt)

/-- `MartinsAxiomBelow ℵ₁` holds unconditionally under standard Lean axioms. -/
theorem martinsAxiomBelow_aleph_one : MartinsAxiomBelow (Cardinal.aleph 1 : Cardinal.{u}) :=
  martinsAxiomBelow_of_le_aleph_one le_rfl

/-- Full Martin's Axiom implies `MartinsAxiomBelow dominatingNumber`. -/
theorem MartinsAxiomFull.martinsAxiomBelow_dominatingNumber (hma : MartinsAxiomFull.{0}) :
    MartinsAxiomBelow dominatingNumber :=
  (martinsAxiomBelow_continuum_iff_martinsAxiomFull.mpr hma).anti dominatingNumber_le_continuum

/-- The Continuum Hypothesis implies `MartinsAxiomBelow dominatingNumber`. -/
theorem ContinuumHypothesis.martinsAxiomBelow_dominatingNumber (hch : ContinuumHypothesis) :
    MartinsAxiomBelow dominatingNumber := hch.martinsAxiomFull.martinsAxiomBelow_dominatingNumber
end MartinsAxiomBelow

/-! ### Covering number of the meager ideal $\mathrm{cov}(\mathcal{M})$ and Polish invariance -/

section CovMeager
private def meagreCoverCards (X : Type*) [TopologicalSpace X] : Set Cardinal :=
  {#𝒰 | (𝒰 : Set (Set X)) (_ : (∀ M ∈ 𝒰, IsMeagre M) ∧ ⋃₀ 𝒰 = Set.univ)}

private lemma nonempty_meagreCoverCards (X : Type*) [TopologicalSpace X] [T1Space X]
    [PerfectSpace X] : (meagreCoverCards X).Nonempty :=
  ⟨#(range fun x : X ↦ ({x} : Set X)), range fun x : X ↦ ({x} : Set X),
    ⟨by rintro _ ⟨x, rfl⟩; exact (countable_singleton x).isMeagre,
      eq_univ_of_forall fun x ↦ mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, rfl⟩⟩, rfl⟩

private lemma aleph0_lt_of_mem_meagreCoverCards {X : Type*} [TopologicalSpace X] [BaireSpace X]
    [Nonempty X] {κ : Cardinal} (hκ : κ ∈ meagreCoverCards X) : ℵ₀ < κ := by
  obtain ⟨𝒰, ⟨hM, hcov⟩, rfl⟩ := hκ; by_contra! hle
  have huniv : IsMeagre (Set.univ : Set X) := by
    rw [← hcov, sUnion_eq_biUnion]; exact isMeagre_biUnion (le_aleph0_iff_set_countable.mp hle) hM
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty huniv

private lemma lt_sInf_meagreCoverCards_iff {X : Type u} [TopologicalSpace X]
    (hne : (meagreCoverCards X).Nonempty) {κ : Cardinal.{u}} :
    κ < sInf (meagreCoverCards X) ↔
      ∀ 𝒰 : Set (Set X), #𝒰 ≤ κ → (∀ M ∈ 𝒰, IsMeagre M) → ⋃₀ 𝒰 ≠ Set.univ := by
  refine ⟨fun hlt 𝒰 hle hM hcov ↦ not_le_of_gt hlt
    ((csInf_le (OrderBot.bddBelow (meagreCoverCards X)) ⟨𝒰, ⟨hM, hcov⟩, rfl⟩).trans hle),
    fun h ↦ by_contra fun hle ↦ ?_⟩
  obtain ⟨𝒰, ⟨hM, hcov⟩, hcard⟩ := csInf_mem hne
  exact h 𝒰 (hcard ▸ le_of_not_gt hle) hM hcov

private lemma meagreCoverCards_eq_of_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : meagreCoverCards X = meagreCoverCards Y := by
  have hsub : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (f : A ≃ₜ B),
      meagreCoverCards A ⊆ meagreCoverCards B := by
    rintro A B _ _ f _ ⟨𝒰, ⟨hM, hcov⟩, rfl⟩
    refine ⟨(Set.image f) '' 𝒰, ⟨?_, eq_univ_of_forall fun y ↦ ?_⟩,
      Cardinal.mk_image_eq f.injective.image_injective⟩
    · rintro _ ⟨M, hM𝒰, rfl⟩; exact f.isInducing.isMeagre_image (hM M hM𝒰)
    · obtain ⟨M, hM𝒰, hxM⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ (f.symm y))
      exact mem_sUnion.mpr ⟨f '' M, ⟨M, hM𝒰, rfl⟩, f.symm y, hxM, f.apply_symm_apply y⟩
  exact Subset.antisymm (hsub e) (hsub e.symm)

private lemma sInf_meagreCoverCards_subtype_eq {X : Type*} [TopologicalSpace X] [BaireSpace X]
    [Nonempty X] [T1Space X] [PerfectSpace X] {Y : Set X} (hYc : IsMeagre Yᶜ) :
    sInf (meagreCoverCards Y) = sInf (meagreCoverCards X) := by
  have hd : Dense Y := dense_of_mem_residual (by simpa [IsMeagre] using hYc)
  have hXne : (meagreCoverCards X).Nonempty := nonempty_meagreCoverCards X
  have hpre : ∀ 𝒰 : Set (Set X), (∀ M ∈ 𝒰, IsMeagre M) ∧ ⋃₀ 𝒰 = Set.univ →
      ∃ 𝒱 : Set (Set Y), ((∀ V ∈ 𝒱, IsMeagre V) ∧ ⋃₀ 𝒱 = Set.univ) ∧ #𝒱 ≤ #𝒰 := by
    intro 𝒰 ⟨hM, hcov⟩
    refine ⟨(fun M ↦ ((↑) : Y → X) ⁻¹' M) '' 𝒰, ⟨?_, eq_univ_of_forall fun y ↦ ?_⟩, mk_image_le⟩
    · rintro _ ⟨M, hM𝒰, rfl⟩; exact Topology.isMeagre_preimage_subtype_val_of_dense hd (hM M hM𝒰)
    · obtain ⟨M, hM𝒰, hyM⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ y.val)
      exact mem_sUnion.mpr ⟨((↑) : Y → X) ⁻¹' M, ⟨M, hM𝒰, rfl⟩, hyM⟩
  have hYne : (meagreCoverCards Y).Nonempty := by
    obtain ⟨_, 𝒰, h𝒰, rfl⟩ := hXne; obtain ⟨𝒱, h𝒱, -⟩ := hpre 𝒰 h𝒰; exact ⟨#𝒱, 𝒱, h𝒱, rfl⟩
  refine le_antisymm (le_csInf hXne ?_) (le_csInf hYne ?_)
  · rintro _ ⟨𝒰, h𝒰, rfl⟩; obtain ⟨𝒱, h𝒱, hle⟩ := hpre 𝒰 h𝒰
    exact (csInf_le (OrderBot.bddBelow (meagreCoverCards Y)) ⟨𝒱, h𝒱, rfl⟩).trans hle
  · rintro _ ⟨𝒱, ⟨hV, hcovV⟩, rfl⟩
    let 𝒰 : Set (Set X) := insert Yᶜ ((Set.image ((↑) : Y → X)) '' 𝒱)
    have h𝒰_mem : #𝒰 ∈ meagreCoverCards X := ⟨𝒰, ⟨fun M hM ↦ ?_, eq_univ_of_forall fun x ↦ ?_⟩, rfl⟩
    · have h𝒰_gt : ℵ₀ < #𝒰 := aleph0_lt_of_mem_meagreCoverCards h𝒰_mem
      have h𝒰_le : #𝒰 ≤ #𝒱 + 1 := mk_insert_le.trans (add_le_add mk_image_le le_rfl)
      have h𝒱_inf : ℵ₀ ≤ #𝒱 := by
        by_contra! hfin
        exact not_le_of_gt (h𝒰_gt.trans_le h𝒰_le) (add_lt_aleph0 hfin one_lt_aleph0).le
      exact (csInf_le (OrderBot.bddBelow _) h𝒰_mem).trans
        (h𝒰_le.trans_eq (add_one_of_aleph0_le h𝒱_inf))
    · rcases mem_insert_iff.mp hM with rfl | ⟨V, hV𝒱, rfl⟩
      · exact hYc
      · exact (hV V hV𝒱).image_val
    · by_cases hxY : x ∈ Y
      · obtain ⟨V, hV𝒱, hxV⟩ := mem_sUnion.mp (hcovV.symm ▸ mem_univ (⟨x, hxY⟩ : Y))
        exact mem_sUnion.mpr ⟨((↑) : Y → X) '' V, mem_insert_of_mem _ ⟨V, hV𝒱, rfl⟩,
          ⟨x, hxY⟩, hxV, rfl⟩
      · exact mem_sUnion.mpr ⟨Yᶜ, mem_insert _ _, hxY⟩

/-- **Covering number of the meager ideal** $\mathrm{cov}(\mathcal{M})$: the minimum cardinality
of a collection of meager subsets of `ℝ` whose union is `ℝ`. -/
noncomputable def covMeager : Cardinal.{0} :=
  sInf {#𝒰 | (𝒰 : Set (Set ℝ)) (_ : (∀ M ∈ 𝒰, IsMeagre M) ∧ ⋃₀ 𝒰 = Set.univ)}

theorem covMeager_def :
    covMeager =
      sInf {#𝒰 | (𝒰 : Set (Set ℝ)) (_ : (∀ M ∈ 𝒰, IsMeagre M) ∧ ⋃₀ 𝒰 = Set.univ)} := by rfl

/-- The set of cardinalities of meager covers of `ℝ` is bounded below. -/
theorem bddBelow_setOf_card_meagre_cover :
    BddBelow {#𝒰 | (𝒰 : Set (Set ℝ)) (_ : (∀ M ∈ 𝒰, IsMeagre M) ∧ ⋃₀ 𝒰 = Set.univ)} :=
  OrderBot.bddBelow _

/-- The set of cardinalities of meager covers of `ℝ` is nonempty (witnessed by singleton sets). -/
theorem nonempty_setOf_card_meagre_cover :
    ({#𝒰 | (𝒰 : Set (Set ℝ)) (_ : (∀ M ∈ 𝒰, IsMeagre M) ∧ ⋃₀ 𝒰 = Set.univ)} :
      Set Cardinal.{0}).Nonempty := nonempty_meagreCoverCards ℝ

/-- Attainment of `Cardinal.covMeager`: there exists a meager cover `𝒰` of `ℝ` with
`#𝒰 = covMeager`. -/
theorem exists_meagre_cover_card_eq_covMeager :
    ∃ 𝒰 : Set (Set ℝ), (∀ M ∈ 𝒰, IsMeagre M) ∧ ⋃₀ 𝒰 = Set.univ ∧ #𝒰 = covMeager :=
  let ⟨𝒰, ⟨hM, hcov⟩, hcard⟩ := csInf_mem nonempty_setOf_card_meagre_cover; ⟨𝒰, hM, hcov, hcard⟩

/-- Every meager cover `𝒰` of `ℝ` has cardinality at least `covMeager`. -/
theorem covMeager_le_of_meagre_cover {𝒰 : Set (Set ℝ)} (hM : ∀ M ∈ 𝒰, IsMeagre M)
    (hcov : ⋃₀ 𝒰 = Set.univ) : covMeager ≤ #𝒰 :=
  csInf_le bddBelow_setOf_card_meagre_cover ⟨𝒰, ⟨hM, hcov⟩, rfl⟩

/-- Threshold characterization of `Cardinal.covMeager`: `κ < covMeager` if and only if no family
of at most `κ` meager subsets of `ℝ` covers `ℝ`. -/
theorem lt_covMeager_iff {κ : Cardinal.{0}} :
    κ < covMeager ↔ ∀ 𝒰 : Set (Set ℝ), #𝒰 ≤ κ → (∀ M ∈ 𝒰, IsMeagre M) → ⋃₀ 𝒰 ≠ Set.univ :=
  lt_sInf_meagreCoverCards_iff (nonempty_meagreCoverCards ℝ)

/-- Any family `𝒰` of meager subsets of `ℝ` with `#𝒰 < covMeager` omits at least one real. -/
theorem exists_notMem_sUnion_of_card_lt_covMeager {𝒰 : Set (Set ℝ)} (hcard : #𝒰 < covMeager)
    (hM : ∀ M ∈ 𝒰, IsMeagre M) : ∃ x : ℝ, x ∉ ⋃₀ 𝒰 := by
  by_contra! hall
  exact (lt_covMeager_iff.mp hcard) 𝒰 le_rfl hM (eq_univ_of_forall hall)

/-- No countable family of meager sets covers `ℝ` (`ℵ₀ < covMeager`). -/
theorem aleph0_lt_covMeager : ℵ₀ < covMeager := by
  obtain ⟨𝒰, hM, hcov, hcard⟩ := exists_meagre_cover_card_eq_covMeager
  exact hcard ▸ aleph0_lt_of_mem_meagreCoverCards ⟨𝒰, ⟨hM, hcov⟩, rfl⟩

/-- The covering number of the meager ideal is uncountable: `ℵ₁ ≤ covMeager`. -/
theorem aleph_one_le_covMeager : Cardinal.aleph 1 ≤ covMeager :=
  aleph_one_le_iff.mpr aleph0_lt_covMeager

/-- The covering number of the meager ideal is at most the continuum: `covMeager ≤ 𝔠`. -/
theorem covMeager_le_continuum : covMeager ≤ 𝔠 := by
  let 𝒰 : Set (Set ℝ) := range fun x : ℝ ↦ ({x} : Set ℝ)
  have hcov : covMeager ≤ #𝒰 := covMeager_le_of_meagre_cover
    (by rintro _ ⟨x, rfl⟩; exact (countable_singleton x).isMeagre)
    (eq_univ_of_forall fun x ↦ mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, rfl⟩)
  exact hcov.trans (mk_range_le.trans_eq mk_real)

/-! #### Polish-space invariance across `ℕ → Bool`, `ℕ → ℕ`, and `ℝ` -/

private lemma exists_wordCylinder_subset_of_isOpen {W : Set (ℕ → Bool)} (hWo : IsOpen W)
    {x : ℕ → Bool} (hxW : x ∈ W) (p : List Bool) (hxp : x ∈ PiNat.wordCylinder p) :
    ∃ q : List Bool, p <+: q ∧ x ∈ PiNat.wordCylinder q ∧ PiNat.wordCylinder q ⊆ W := by
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hWo x hxW
  let L : ℕ := max (I.sup id + 1) p.length
  let q : List Bool := (PiNat.res x L).reverse
  have hxq : x ∈ PiNat.wordCylinder q := by
    rw [PiNat.wordCylinder_reverse_res]; exact PiNat.self_mem_cylinder x L
  have hpq : p <+: q := by
    rw [← PiNat.wordCylinder_subset_wordCylinder_iff, PiNat.wordCylinder_reverse_res,
      ← PiNat.cylinder_eq_wordCylinder hxp]
    exact PiNat.cylinder_anti x (le_max_right _ _)
  refine ⟨q, hpq, hxq, fun z hz ↦ hsub fun i hi ↦ ?_⟩
  rw [PiNat.wordCylinder_reverse_res] at hz
  have hiL : i < L :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) (le_max_left _ _)
  exact PiNat.mem_cylinder_iff.mp hz i hiL ▸ (hu i hi).2

private lemma perfectSpace_cantor : PerfectSpace (ℕ → Bool) where
  univ_preperfect := preperfect_iff_nhds.mpr fun x _ U hU ↦ by
    obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.mp hU
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hWo x hxW
    let N : ℕ := I.sup id + 1
    let y : ℕ → Bool := fun n ↦ if n = N then !x N else x n
    refine ⟨y, ⟨hWU (hsub fun i hi ↦ ?_), mem_univ y⟩, fun hxy ↦ ?_⟩
    · have hiN : i ≠ N := ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
      simpa [y, hiN] using (hu i hi).2
    · have hN := congrFun hxy N; cases h : x N <;> simp [y, h] at hN

private lemma countable_eventually_const_bool (b : Bool) :
    {x : ℕ → Bool | ∃ m : ℕ, ∀ n ≥ m, x n = b}.Countable := by
  have heq : {x : ℕ → Bool | ∃ m : ℕ, ∀ n ≥ m, x n = b} =
      ⋃ m : ℕ, {x : ℕ → Bool | ∀ n ≥ m, x n = b} := by ext x; simp
  rw [heq]; refine countable_iUnion fun m ↦ Function.Injective.countable
    (f := fun (x : {x : ℕ → Bool | ∀ n ≥ m, x n = b}) (i : Fin m) ↦ x.val i.val) ?_
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy; ext n
  exact if hlt : n < m then congrFun hxy ⟨n, hlt⟩ else (hx n (le_of_not_gt hlt)).trans
    (hy n (le_of_not_gt hlt)).symm

private def nonConstCantor : Set (ℕ → Bool) :=
  {x | (∀ m, ∃ n ≥ m, x n = true) ∧ (∀ m, ∃ n ≥ m, x n = false)}

private lemma countable_compl_infinitelyManyTrue : Descriptive.infinitelyManyTrueᶜ.Countable :=
  (countable_eventually_const_bool false).mono fun x hx ↦ by
    rw [mem_compl_iff, Descriptive.mem_infinitelyManyTrue_iff] at hx; push Not at hx; simpa using hx

private lemma countable_compl_nonConstCantor :
    (nonConstCantorᶜ : Set (ℕ → Bool)).Countable := by
  refine ((countable_eventually_const_bool false).union
    (countable_eventually_const_bool true)).mono fun x hx ↦ ?_
  simp only [nonConstCantor, mem_compl_iff, mem_ofPred_eq, not_and_or] at hx
  rcases hx with h1 | h2
  · push Not at h1; exact Or.inl (by simpa using h1)
  · push Not at h2; exact Or.inr (by simpa using h2)

private noncomputable def binaryEval (x : ℕ → Bool) : ℝ := (1 / 2 : ℝ) * cantorFunction (1 / 2) x

private lemma continuous_binaryEval : Continuous binaryEval :=
  continuous_const.mul <| continuous_tsum
    (fun n ↦ (continuous_of_discreteTopology (f := fun b : Bool ↦ cond b ((1 / 2 : ℝ) ^ n) 0)).comp
      (continuous_apply n))
    summable_geometric_two (fun n x ↦ by cases h : x n <;> simp [cantorFunctionAux, h])

private lemma binaryEval_headTail (b : Bool) (x : ℕ → Bool) :
    binaryEval (PiNat.headTail (b, x)) =
      (if b then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * binaryEval x := by
  simp only [binaryEval]; rw [cantorFunction_succ _ (by norm_num) (by norm_num)]
  simp only [PiNat.headTail_zero, PiNat.headTail_succ]; cases b
  · simp
  · simp; ring

private lemma binaryEval_shift_decomp (x : ℕ → Bool) :
    binaryEval x = (if x 0 then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * binaryEval (PiNat.shift x) := by
  conv_lhs => rw [← PiNat.headTail_zero_shift x]
  exact binaryEval_headTail (x 0) (PiNat.shift x)

private lemma shift_mem_nonConstCantor {x : ℕ → Bool} (hx : x ∈ nonConstCantor) :
    PiNat.shift x ∈ nonConstCantor :=
  ⟨fun m ↦ let ⟨n, hn, hxn⟩ := hx.1 (m + 1)
    ⟨n - 1, by omega, by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hxn⟩,
   fun m ↦ let ⟨n, hn, hxn⟩ := hx.2 (m + 1)
    ⟨n - 1, by omega, by simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hxn⟩⟩

private lemma binaryEval_const_false : binaryEval (fun _ ↦ false) = 0 := by
  simp [binaryEval, cantorFunction, cantorFunctionAux]

private lemma binaryEval_const_true : binaryEval (fun _ ↦ true) = 1 := by
  have hfun : cantorFunctionAux (1 / 2) (fun _ : ℕ ↦ true) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ n := by
    ext n; simp [cantorFunctionAux]
  rw [binaryEval, cantorFunction, hfun, tsum_geometric_two]; norm_num

private lemma binaryEval_mem_Icc (x : ℕ → Bool) : binaryEval x ∈ Icc (0 : ℝ) 1 := by
  have hc0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hc1 : (1 / 2 : ℝ) < 1 := by norm_num
  exact ⟨binaryEval_const_false ▸ mul_le_mul_of_nonneg_left
      (cantorFunction_le hc0 hc1 fun _ h ↦ False.elim (by simp at h)) hc0,
    binaryEval_const_true ▸ mul_le_mul_of_nonneg_left
      (cantorFunction_le hc0 hc1 fun _ _ ↦ rfl) hc0⟩

private lemma binaryEval_mem_Ioo_of_nonConstCantor {x : ℕ → Bool} (hx : x ∈ nonConstCantor) :
    binaryEval x ∈ Ioo (0 : ℝ) 1 := by
  have hc0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hc1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hsum : Summable (cantorFunctionAux (1 / 2) x) := summable_cantor_function x hc0 hc1
  refine ⟨let ⟨n, _, hxn⟩ := hx.1 0; mul_pos (by norm_num)
    (hsum.tsum_pos (fun _ ↦ cantorFunctionAux_nonneg hc0) n (by simp [hxn])), ?_⟩
  obtain ⟨n, -, hxn⟩ := hx.2 0
  rw [← binaryEval_const_true]; refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  have hfun : cantorFunctionAux (1 / 2) (fun _ : ℕ ↦ true) = fun k : ℕ ↦ (1 / 2 : ℝ) ^ k := by
    ext k; simp [cantorFunctionAux]
  rw [cantorFunction, cantorFunction, hfun]
  exact hsum.tsum_lt_tsum (i := n) (fun k ↦ by cases hk : x k <;> simp [hk])
    (by simp [hxn]) summable_geometric_two

private noncomputable def dyadicLeft : List Bool → ℝ
  | [] => 0
  | false :: w => (1 / 2 : ℝ) * dyadicLeft w
  | true :: w => 1 / 2 + (1 / 2 : ℝ) * dyadicLeft w

private noncomputable def dyadicRight : List Bool → ℝ
  | [] => 1
  | false :: w => (1 / 2 : ℝ) * dyadicRight w
  | true :: w => 1 / 2 + (1 / 2 : ℝ) * dyadicRight w

private lemma dyadicLeft_nonneg (w : List Bool) : 0 ≤ dyadicLeft w := by
  induction w with
  | nil => simp [dyadicLeft]
  | cons b w ih => cases b <;> simp [dyadicLeft] <;> linarith

private lemma dyadicRight_le_one (w : List Bool) : dyadicRight w ≤ 1 := by
  induction w with
  | nil => simp [dyadicRight]
  | cons b w ih => cases b <;> simp [dyadicRight] <;> linarith

private lemma mem_wordCylinder_iff_binaryEval_mem_Ioo (w : List Bool) {x : ℕ → Bool}
    (hx : x ∈ nonConstCantor) :
    x ∈ PiNat.wordCylinder w ↔ binaryEval x ∈ Ioo (dyadicLeft w) (dyadicRight w) := by
  induction w generalizing x with
  | nil => simp [dyadicLeft, dyadicRight, binaryEval_mem_Ioo_of_nonConstCantor hx]
  | cons b w ih =>
    have hcyl : x ∈ PiNat.wordCylinder (b :: w) ↔
        x 0 = b ∧ PiNat.shift x ∈ PiNat.wordCylinder w := by
      rw [PiNat.mem_wordCylinder_iff, PiNat.mem_wordCylinder_iff]
      refine ⟨fun h ↦ ⟨h 0 (by simp), fun i hi ↦ by simpa using h (i + 1) (Nat.succ_lt_succ hi)⟩,
        fun ⟨h0, hs⟩ i hi ↦ ?_⟩
      cases i with
      | zero => simpa using h0
      | succ i => exact hs i (Nat.lt_of_succ_lt_succ hi)
    rw [hcyl, ih (shift_mem_nonConstCantor hx), binaryEval_shift_decomp x]
    have hsh := binaryEval_mem_Ioo_of_nonConstCantor (shift_mem_nonConstCantor hx)
    have hL := dyadicLeft_nonneg w; have hR := dyadicRight_le_one w
    cases b <;> cases hx0 : x 0
    · simp only [dyadicLeft, dyadicRight, Bool.false_eq_true, ↓reduceIte, mem_Ioo, true_and]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    · simp only [dyadicLeft, dyadicRight, ↓reduceIte, mem_Ioo]
      exact ⟨fun ⟨h, _⟩ ↦ by simp at h, fun ⟨_, h2⟩ ↦ by linarith [hsh.1, hR]⟩
    · simp only [dyadicLeft, dyadicRight, Bool.false_eq_true, ↓reduceIte, mem_Ioo]
      exact ⟨fun ⟨h, _⟩ ↦ by simp at h, fun ⟨h1, _⟩ ↦ by linarith [hsh.2, hL]⟩
    · simp only [dyadicLeft, dyadicRight, ↓reduceIte, mem_Ioo, true_and]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma range_binaryEval_eq_Icc : range binaryEval = Icc (0 : ℝ) 1 := by
  refine Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact binaryEval_mem_Icc x) ?_
  have hK_closed : IsClosed (range binaryEval) := (isCompact_range continuous_binaryEval).isClosed
  have h0 : (0 : ℝ) ∈ range binaryEval := ⟨fun _ ↦ false, binaryEval_const_false⟩
  have hhalf : ∀ r ∈ range binaryEval,
      (1 / 2 : ℝ) * r ∈ range binaryEval ∧ 1 / 2 + (1 / 2 : ℝ) * r ∈ range binaryEval := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨PiNat.headTail (false, x), by simp [binaryEval_headTail]⟩,
      ⟨PiNat.headTail (true, x), by simp [binaryEval_headTail]⟩⟩
  have happrox : ∀ (n : ℕ), ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ r ∈ range binaryEval, |t - r| ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => exact fun t ht ↦ ⟨0, h0, by simp [abs_of_nonneg ht.1, ht.2]⟩
    | succ n ih =>
      intro t ht; rcases le_total t (1 / 2) with hle | hge
      · obtain ⟨r, hr, hdist⟩ := ih (2 * t) ⟨by linarith [ht.1], by linarith⟩
        refine ⟨(1 / 2 : ℝ) * r, (hhalf r hr).1, ?_⟩
        rw [show t - (1 / 2 : ℝ) * r = (1 / 2 : ℝ) * (2 * t - r) by ring, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_succ']
        exact mul_le_mul_of_nonneg_left hdist (by norm_num)
      · obtain ⟨r, hr, hdist⟩ := ih (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
        refine ⟨1 / 2 + (1 / 2 : ℝ) * r, (hhalf r hr).2, ?_⟩
        rw [show t - (1 / 2 + (1 / 2 : ℝ) * r) = (1 / 2 : ℝ) * ((2 * t - 1) - r) by ring, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_succ']
        exact mul_le_mul_of_nonneg_left hdist (by norm_num)
  intro t ht; rw [← hK_closed.closure_eq, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨r, hr, hdist⟩ := happrox n t ht
  exact ⟨r, hr, by rw [Real.dist_eq]; exact hdist.trans_lt hn⟩

private noncomputable def iooZeroOneOrderIsoNegOneOne : Ioo (0 : ℝ) 1 ≃o Ioo (-1 : ℝ) 1 where
  toFun x := ⟨2 * x.val - 1, by linarith [x.property.1], by linarith [x.property.2]⟩
  invFun y := ⟨(y.val + 1) / 2, by linarith [y.property.1], by linarith [y.property.2]⟩
  left_inv x := Subtype.ext (by ring)
  right_inv y := Subtype.ext (by ring)
  map_rel_iff' := fun {a b} ↦ by
    change 2 * a.val - 1 ≤ 2 * b.val - 1 ↔ a.val ≤ b.val; constructor <;> intro h <;> linarith

private noncomputable def iooZeroOneHomeomorphReal : Ioo (0 : ℝ) 1 ≃ₜ ℝ :=
  (iooZeroOneOrderIsoNegOneOne.trans (orderIsoIooNegOneOne ℝ).symm).toHomeomorph

private noncomputable def nonConstCantorToReal (x : nonConstCantor) : ℝ :=
  iooZeroOneHomeomorphReal ⟨binaryEval x.val, binaryEval_mem_Ioo_of_nonConstCantor x.property⟩

private lemma isEmbedding_nonConstCantorToReal : Topology.IsEmbedding nonConstCantorToReal := by
  have hinj : Function.Injective (fun x : nonConstCantor ↦
      (⟨binaryEval x.val, binaryEval_mem_Ioo_of_nonConstCantor x.property⟩ : Ioo (0 : ℝ) 1)) := by
    intro x y hxy; have heval : binaryEval x.val = binaryEval y.val := congrArg Subtype.val hxy
    ext n; by_contra hne
    let w : List Bool := (PiNat.res x.val (n + 1)).reverse
    have hxw : x.val ∈ PiNat.wordCylinder w := by
      rw [PiNat.wordCylinder_reverse_res]; exact PiNat.self_mem_cylinder x.val (n + 1)
    have hyw : y.val ∈ PiNat.wordCylinder w := by
      rw [mem_wordCylinder_iff_binaryEval_mem_Ioo w y.property, ← heval]
      exact (mem_wordCylinder_iff_binaryEval_mem_Ioo w x.property).mp hxw
    rw [PiNat.wordCylinder_reverse_res] at hyw
    exact hne (PiNat.mem_cylinder_iff.mp hyw n (Nat.lt_succ_self n)).symm
  refine iooZeroOneHomeomorphReal.isEmbedding.comp ⟨⟨le_antisymm
    ((continuous_binaryEval.comp continuous_subtypeVal).subtype_mk _).le_induced ?_⟩, hinj⟩
  rw [le_iff_nhds]; intro x U hU; rw [nhds_induced, mem_comap] at hU ⊢
  obtain ⟨V, hVx, hVU⟩ := hU
  obtain ⟨W, hW_sub, hWo, hxW⟩ := mem_nhds_iff.mp hVx
  obtain ⟨w, -, hxw, hwW⟩ := exists_wordCylinder_subset_of_isOpen hWo hxW [] (by simp)
  refine ⟨(Subtype.val : Ioo (0 : ℝ) 1 → ℝ) ⁻¹' Ioo (dyadicLeft w) (dyadicRight w),
    (isOpen_Ioo.preimage continuous_subtypeVal).mem_nhds
      ((mem_wordCylinder_iff_binaryEval_mem_Ioo w x.property).mp hxw),
    fun y hy ↦ hVU (hW_sub (hwW ((mem_wordCylinder_iff_binaryEval_mem_Ioo w y.property).mpr hy)))⟩

private lemma countable_compl_range_nonConstCantorToReal :
    (range nonConstCantorToReal)ᶜ.Countable := by
  let S : Set (Ioo (0 : ℝ) 1) :=
    range fun x : nonConstCantor ↦ ⟨binaryEval x.val, binaryEval_mem_Ioo_of_nonConstCantor
        x.property⟩
  have hSc : Sᶜ.Countable := by
    let T : Set (ℕ → Bool) := nonConstCantorᶜ
    have : Countable T := countable_compl_nonConstCantor.to_subtype
    refine ((countable_range (fun x : T ↦ binaryEval x.val)).preimage Subtype.val_injective).mono
      fun y hy ↦ ?_
    have hyIcc : y.val ∈ Icc (0 : ℝ) 1 := ⟨y.property.1.le, y.property.2.le⟩
    rw [← range_binaryEval_eq_Icc] at hyIcc
    obtain ⟨x, hx⟩ := hyIcc
    by_cases hxn : x ∈ nonConstCantor
    · exact False.elim (hy ⟨⟨x, hxn⟩, Subtype.ext hx⟩)
    · exact ⟨⟨x, hxn⟩, hx⟩
  have heq : (range nonConstCantorToReal)ᶜ = iooZeroOneHomeomorphReal '' Sᶜ := by
    ext r; simp only [nonConstCantorToReal, mem_compl_iff, mem_range, mem_image, S]
    refine ⟨fun hr ↦ ⟨iooZeroOneHomeomorphReal.symm r, fun ⟨x, hx⟩ ↦ hr ⟨x, by simp [hx]⟩,
      iooZeroOneHomeomorphReal.apply_symm_apply r⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩ ⟨x, hx⟩
    exact hy ⟨x, iooZeroOneHomeomorphReal.injective hx⟩
  exact heq ▸ hSc.image _

/-- **Cantor-space invariance of $\mathrm{cov}(\mathcal{M})$**: `Cardinal.covMeager` equals the
minimum cardinality of a meager cover of Cantor space `ℕ → Bool`. -/
theorem covMeager_eq_sInf_cantor :
    covMeager =
      sInf {#𝒰 | (𝒰 : Set (Set (ℕ → Bool))) (_ : (∀ M ∈ 𝒰, IsMeagre M) ∧ ⋃₀ 𝒰 = Set.univ)} := by
  have _ : PerfectSpace (ℕ → Bool) := perfectSpace_cantor
  change sInf (meagreCoverCards ℝ) = sInf (meagreCoverCards (ℕ → Bool))
  rw [← sInf_meagreCoverCards_subtype_eq countable_compl_range_nonConstCantorToReal.isMeagre,
    ← meagreCoverCards_eq_of_homeomorph isEmbedding_nonConstCantorToReal.toHomeomorph,
    sInf_meagreCoverCards_subtype_eq countable_compl_nonConstCantor.isMeagre]

/-- **Baire-space invariance of $\mathrm{cov}(\mathcal{M})$**: `Cardinal.covMeager` equals the
minimum cardinality of a meager cover of Baire space `ℕ → ℕ`. -/
theorem covMeager_eq_sInf_baire :
    covMeager =
      sInf {#𝒰 | (𝒰 : Set (Set (ℕ → ℕ))) (_ : (∀ M ∈ 𝒰, IsMeagre M) ∧ ⋃₀ 𝒰 = Set.univ)} := by
  have _ : PerfectSpace (ℕ → Bool) := perfectSpace_cantor
  rw [covMeager_eq_sInf_cantor]
  change sInf (meagreCoverCards (ℕ → Bool)) = sInf (meagreCoverCards (ℕ → ℕ))
  rw [← sInf_meagreCoverCards_subtype_eq countable_compl_infinitelyManyTrue.isMeagre,
    ← meagreCoverCards_eq_of_homeomorph Descriptive.baireHomeomorphInfinitelyManyTrue]

/-- Threshold characterization of `Cardinal.covMeager` on Cantor space `ℕ → Bool`. -/
theorem lt_covMeager_iff_cantor {κ : Cardinal.{0}} :
    κ < covMeager ↔
      ∀ 𝒰 : Set (Set (ℕ → Bool)), #𝒰 ≤ κ → (∀ M ∈ 𝒰, IsMeagre M) → ⋃₀ 𝒰 ≠ Set.univ := by
  have _ : PerfectSpace (ℕ → Bool) := perfectSpace_cantor
  rw [covMeager_eq_sInf_cantor]
  exact lt_sInf_meagreCoverCards_iff (nonempty_meagreCoverCards (ℕ → Bool))

/-- Threshold characterization of `Cardinal.covMeager` on Baire space `ℕ → ℕ`. -/
theorem lt_covMeager_iff_baire {κ : Cardinal.{0}} :
    κ < covMeager ↔
      ∀ 𝒰 : Set (Set (ℕ → ℕ)), #𝒰 ≤ κ → (∀ M ∈ 𝒰, IsMeagre M) → ⋃₀ 𝒰 ≠ Set.univ := by
  have hne : (meagreCoverCards (ℕ → ℕ)).Nonempty := by
    have _ : PerfectSpace (ℕ → Bool) := perfectSpace_cantor
    rw [meagreCoverCards_eq_of_homeomorph Descriptive.baireHomeomorphInfinitelyManyTrue]
    obtain ⟨_, 𝒰, ⟨hM, hcov⟩, rfl⟩ := nonempty_meagreCoverCards (ℕ → Bool)
    have hd : Dense Descriptive.infinitelyManyTrue :=
      dense_of_mem_residual (by simpa [IsMeagre] using countable_compl_infinitelyManyTrue.isMeagre)
    let φ : Set (ℕ → Bool) → Set Descriptive.infinitelyManyTrue :=
      fun M ↦ ((↑) : Descriptive.infinitelyManyTrue → ℕ → Bool) ⁻¹' M
    refine ⟨#(φ '' 𝒰), φ '' 𝒰, ⟨?_, eq_univ_of_forall fun x ↦ ?_⟩, rfl⟩
    · rintro _ ⟨M, hM𝒰, rfl⟩; exact Topology.isMeagre_preimage_subtype_val_of_dense hd (hM M hM𝒰)
    · obtain ⟨M, hM𝒰, hxM⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ x.val)
      exact mem_sUnion.mpr ⟨φ M, ⟨M, hM𝒰, rfl⟩, hxM⟩
  rw [covMeager_eq_sInf_baire]
  exact lt_sInf_meagreCoverCards_iff hne

end CovMeager

end Cardinal

/-! ### Countable-poset generic filters below $\mathrm{cov}(\mathcal{M})$ and $\mathrm{MA}$ -/

namespace Order
section GenericBelowCovMeager
private noncomputable def greedyChain {P : Type u} [Preorder P] (e : ℕ → P)
    [DecidableRel (· ≤ · : P → P → Prop)] (α : ℕ → ℕ) : ℕ → P
  | 0 => e (α 0)
  | k + 1 => if e (α (k + 1)) ≤ greedyChain e α k then e (α (k + 1)) else greedyChain e α k

private lemma antitone_greedyChain {P : Type u} [Preorder P] (e : ℕ → P)
    [DecidableRel (· ≤ · : P → P → Prop)] (α : ℕ → ℕ) : Antitone (greedyChain e α) :=
  antitone_nat_of_succ_le fun k ↦ by
    dsimp only [greedyChain]; split_ifs with h; exacts [h, le_rfl]

private lemma greedyChain_congr {P : Type u} [Preorder P] (e : ℕ → P)
    [DecidableRel (· ≤ · : P → P → Prop)] {α β : ℕ → ℕ} {k : ℕ}
    (h : ∀ i ≤ k, α i = β i) : greedyChain e α k = greedyChain e β k := by
  induction k with
  | zero => simp [greedyChain, h 0 le_rfl]
  | succ k ih =>
    simp [greedyChain, ih fun i hi ↦ h i (hi.trans (Nat.le_succ k)), h (k + 1) le_rfl]

/-- **Generic filter existence below `covMeager` on countable preorders** (universe-polymorphic):
every nonempty countable preorder `P : Type u` admits a `𝒟`-generic `Order.PFilter P` for any
family `𝒟 : Set (Set P)` of downward-dense sets with `#𝒟 < lift.{u} Cardinal.covMeager`. -/
theorem exists_pfilter_isGeneric_of_lt_covMeager {P : Type u} [Preorder P] [Nonempty P]
    [Countable P] {𝒟 : Set (Set P)} (hdense : ∀ D ∈ 𝒟, IsDenseSet D)
    (hcard : #𝒟 < Cardinal.lift.{u} Cardinal.covMeager) :
    ∃ G : PFilter P, G.IsGeneric 𝒟 := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat P
  let U : Set P → Set (ℕ → ℕ) := fun D ↦ {α : ℕ → ℕ | ∃ k : ℕ, greedyChain e α k ∈ D}
  have hUo : ∀ D : Set P, IsOpen (U D) := fun D ↦ isOpen_iff_mem_nhds.mpr fun α ⟨k, hkD⟩ ↦
    mem_of_superset ((PiNat.isOpen_cylinder (fun _ : ℕ ↦ ℕ) α (k + 1)).mem_nhds
      (PiNat.self_mem_cylinder α (k + 1))) fun β hβ ↦
      ⟨k, greedyChain_congr e (fun i hi ↦
        PiNat.mem_cylinder_iff.mp hβ i (Nat.lt_succ_of_le hi)) ▸ hkD⟩
  have hUd : ∀ D ∈ 𝒟, Dense (U D) := fun D hD ↦ dense_iff_inter_open.mpr fun V hVo ⟨β, hβV⟩ ↦ by
    obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.mp hVo β hβV
    let k : ℕ := I.sup id
    obtain ⟨q, hqD, hqle⟩ := isDenseSet_iff.mp (hdense D hD) (greedyChain e β k)
    obtain ⟨m, rfl⟩ := he q
    let α : ℕ → ℕ := fun i ↦ if i ≤ k then β i else m
    have hck : greedyChain e α k = greedyChain e β k :=
      greedyChain_congr e fun i hi ↦ by simp [α, hi]
    refine ⟨α, hsub fun i hi ↦ ?_, k + 1, by simp [greedyChain, hck, α, hqle, hqD]⟩
    have hik : i ≤ k := Finset.le_sup (f := id) hi
    simpa [α, hik] using (ht i hi).2
  let f : 𝒟 → Set (ℕ → ℕ) := fun D ↦ (U D.val)ᶜ
  have hrange_lt : #(range f) < Cardinal.covMeager := Cardinal.lift_lt.mp <|
    (Cardinal.mk_range_le_lift (f := f)).trans_lt (by simpa using hcard)
  have hM : ∀ M ∈ range f, IsMeagre M := by
    rintro _ ⟨D, rfl⟩
    exact (isClosed_compl_and_isNowhereDense_compl.mpr ⟨hUo D.val, hUd D.val D.property⟩).2.isMeagre
  have hex_pt : ∃ α : ℕ → ℕ, α ∉ ⋃₀ range f := by
    by_contra! hall
    exact (Cardinal.lt_covMeager_iff_baire.mp hrange_lt) (range f) le_rfl hM
      (eq_univ_of_forall hall)
  obtain ⟨α, hα⟩ := hex_pt
  have hPF : IsPFilter {p : P | ∃ k : ℕ, greedyChain e α k ≤ p} := IsPFilter.of_def
    ⟨greedyChain e α 0, 0, le_rfl⟩
    (fun p ⟨k₁, hk₁⟩ q ⟨k₂, hk₂⟩ ↦ ⟨greedyChain e α (max k₁ k₂), ⟨max k₁ k₂, le_rfl⟩,
      (antitone_greedyChain e α (le_max_left k₁ k₂)).trans hk₁,
      (antitone_greedyChain e α (le_max_right k₁ k₂)).trans hk₂⟩)
    (fun hle ⟨k, hk⟩ ↦ ⟨k, hk.trans hle⟩)
  refine ⟨hPF.toPFilter, PFilter.isGeneric_iff.mpr fun D hD ↦ ?_⟩
  have hαU : α ∈ U D := by_contra fun hnot ↦ hα (mem_sUnion.mpr ⟨(U D)ᶜ, ⟨⟨D, hD⟩, rfl⟩, hnot⟩)
  obtain ⟨k, hkD⟩ := hαU
  exact ⟨greedyChain e α k, hkD, k, le_rfl⟩

/-- `Type 0` specialization of `Order.exists_pfilter_isGeneric_of_lt_covMeager`. -/
theorem exists_pfilter_isGeneric_of_card_lt_covMeager {P : Type} [Preorder P] [Nonempty P]
    [Countable P] {𝒟 : Set (Set P)} (hdense : ∀ D ∈ 𝒟, IsDenseSet D)
    (hcard : #𝒟 < Cardinal.covMeager) : ∃ G : PFilter P, G.IsGeneric 𝒟 :=
  exists_pfilter_isGeneric_of_lt_covMeager hdense (by simpa using hcard)

end GenericBelowCovMeager

end Order

namespace Cardinal

section MartinsAxiomBounds

private structure CantorWordPoset : Type where
  val : List Bool

private instance : Preorder CantorWordPoset where
  le t s := s.val <+: t.val
  le_refl s := List.prefix_refl s.val
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁

private instance : Nonempty CantorWordPoset := ⟨⟨[]⟩⟩

private instance : Countable CantorWordPoset :=
  Function.Injective.countable (f := CantorWordPoset.val) fun ⟨_⟩ ⟨_⟩ h ↦ congrArg _ h

/-- Under `Cardinal.MartinsAxiom κ`, `κ` is strictly below `Cardinal.covMeager`. -/
theorem MartinsAxiom.lt_covMeager {κ : Cardinal.{0}} (hma : MartinsAxiom.{0} κ) :
    κ < covMeager := by
  rcases le_or_gt κ ℵ₀ with hκ0 | hκ0
  · exact hκ0.trans_lt aleph0_lt_covMeager
  rw [lt_covMeager_iff_cantor]; intro 𝒰 h𝒰_le hM hcov; classical
  have hex_seq : ∀ M : 𝒰, ∃ C : ℕ → Set (ℕ → Bool),
      (∀ n, IsClosed (C n) ∧ IsNowhereDense (C n)) ∧ M.val ⊆ ⋃ n, C n := fun M ↦ by
    obtain ⟨S, hSnd, hScnt, hsub⟩ :=
        isMeagre_iff_countable_union_isNowhereDense.mp (hM M.val M.property)
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ ↦ ∅, fun _ ↦ ⟨isClosed_empty, isNowhereDense_empty⟩, by simpa using hsub⟩
    · obtain ⟨g, rfl⟩ := hScnt.exists_eq_range hne
      refine ⟨fun n ↦ closure (g n), fun n ↦ ⟨isClosed_closure, (hSnd _ ⟨n, rfl⟩).closure⟩,
        fun x hx ↦ ?_⟩
      obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := mem_sUnion.mp (hsub hx)
      exact mem_iUnion.mpr ⟨n, subset_closure hxn⟩
  choose C hC_clnd hC_cov using hex_seq
  let Davoid : 𝒰 × ℕ → Set CantorWordPoset :=
    fun p ↦ {s | Disjoint (PiNat.wordCylinder s.val) (C p.1 p.2)}
  let Dlen : ℕ → Set CantorWordPoset := fun m ↦ {s | m ≤ s.val.length}
  let 𝒟 : Set (Set CantorWordPoset) := range Davoid ∪ range Dlen
  have hdense : ∀ D ∈ 𝒟, Order.IsDenseSet D := fun D hD ↦ Order.isDenseSet_iff.mpr <| by
    rcases hD with ⟨⟨M, n⟩, rfl⟩ | ⟨m, rfl⟩
    · rintro ⟨p⟩; obtain ⟨hCo, hCd⟩ := isClosed_isNowhereDense_iff_compl.mp (hC_clnd M n)
      obtain ⟨x, hxp, hxC⟩ := hCd.inter_open_nonempty (PiNat.wordCylinder p)
        (PiNat.isOpen_wordCylinder p) (PiNat.wordCylinder_nonempty p)
      obtain ⟨q, hpq, -, hq_sub⟩ := exists_wordCylinder_subset_of_isOpen hCo hxC p hxp
      exact ⟨⟨q⟩, subset_compl_iff_disjoint_right.mp hq_sub, hpq⟩
    · rintro ⟨p⟩; refine ⟨⟨p ++ List.replicate m false⟩, ?_, List.prefix_append p _⟩
      dsimp only [Dlen]; rw [mem_ofPred_eq]; simp
  have hmk : #𝒟 ≤ κ := (mk_union_le _ _).trans <|
    (add_le_add (mk_range_le.trans <| by
        simpa [mul_aleph0_eq hκ0.le] using mul_le_mul' h𝒰_le (le_rfl : ℵ₀ ≤ ℵ₀))
      (mk_range_le.trans (by simpa using hκ0.le))).trans_eq (add_eq_self hκ0.le)
  obtain ⟨G, hG⟩ := martinsAxiom_iff.mp hma CantorWordPoset inferInstance 𝒟 hdense hmk
  let xG : ℕ → Bool := fun n ↦
    if h : ∃ s ∈ G, n < s.val.length then h.choose.val[n]'(h.choose_spec.2) else false
  have hxG_cyl : ∀ s ∈ G, xG ∈ PiNat.wordCylinder s.val := fun s hs ↦
    PiNat.mem_wordCylinder_iff.mpr fun n hn ↦ by
      have hex : ∃ t ∈ G, n < t.val.length := ⟨s, hs, hn⟩
      obtain ⟨r, -, hrt, hrs⟩ := G.directed hex.choose hex.choose_spec.1 s hs
      exact (by simp [xG, hex] : xG n = hex.choose.val[n]'(hex.choose_spec.2)).trans
        ((hrt.getElem hex.choose_spec.2).trans (hrs.getElem hn).symm)
  obtain ⟨M₀, hM₀𝒰, hxGM₀⟩ := mem_sUnion.mp (hcov.symm ▸ mem_univ xG)
  obtain ⟨n₀, hxn₀⟩ := mem_iUnion.mp (hC_cov ⟨M₀, hM₀𝒰⟩ hxGM₀)
  obtain ⟨s, hsD, hsG⟩ := Order.PFilter.isGeneric_iff.mp hG
    (Davoid (⟨M₀, hM₀𝒰⟩, n₀)) (Or.inl ⟨(⟨M₀, hM₀𝒰⟩, n₀), rfl⟩)
  exact Set.disjoint_left.mp hsD (hxG_cyl s hsG) hxn₀
end MartinsAxiomBounds
end Cardinal
end
