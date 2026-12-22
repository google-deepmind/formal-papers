/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Topology.Digital.Homotopy

/-!
# Digital Homotopic Distance, LS-Category, and Topological Complexity

$\mathbb{N} \cup \{\infty\}$-valued (`ℕ∞`) digital homotopic distance and its unification of
digital Lusternik–Schnirelmann category, Farber and higher digital topological complexity,
Pavešić sectional map complexity on $E \times B$, and domain fiberwise complexity on $E^n$,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `SimpleGraph.Digital.HasDigitalHomotopicCover`: cover of `A` by `q + 1` subsets on each of
  which all maps `h i` are pairwise digitally homotopic.
- `SimpleGraph.Digital.digitalHigherDist`: higher digital homotopic distance
  $\mathrm{D}_{\kappa, \mu}(h_0, \dots, h_{n-1}) \in \mathbb{N} \cup \{\infty\}$.
- `SimpleGraph.Digital.digitalDist`: binary digital homotopic distance
  $\mathrm{D}_{\kappa, \mu}(h, k) \in \mathbb{N} \cup \{\infty\}$.
- `SimpleGraph.Digital.HasDigitalCatCover`: cover of `A` by `q + 1` subsets on each of which
  `h : A → B` is digitally nullhomotopic.
- `SimpleGraph.Digital.digitalMapCat`, `SimpleGraph.Digital.digitalCat`: digital
  Lusternik–Schnirelmann category $\mathrm{cat}(h; \kappa, \mu)$ of a map and
  $\mathrm{cat}(A, \kappa)$ of a digital image.
- `SimpleGraph.Digital.HasDigitalMapTCCover`, `SimpleGraph.Digital.digitalMapTC`,
  `SimpleGraph.Digital.digitalTC`: Pavešić sectional map complexity $\mathrm{TC}(h; \kappa, \mu)$
  and Farber's digital topological complexity $\mathrm{TC}(A, \kappa)$.
- `SimpleGraph.Digital.digitalHigherTC`: higher digital topological complexity
  $n\text{-}\mathrm{TC}(A, \kappa)$ (normalized so `digitalHigherTC 1 κ = 1`).
- `SimpleGraph.Digital.digitalDomHigherMapTC`, `SimpleGraph.Digital.digitalDomMapTC`: higher and
  binary domain fiberwise complexities $n\text{-}\mathrm{TC}^{\mathrm{dom}}(h)$ and
  $\mathrm{TC}^{\mathrm{dom}}(h)$ on $E^n$ and $E \times E$.

## Main results

- **Cover & zero-distance characterizations**: `digitalHigherDist_le_coe_iff`,
  `le_digitalHigherDist_iff`, `digitalHigherDist_eq_zero_iff`,
  `digitalHigherDist_eq_zero_of_isEmpty`, `digitalDist_le_coe_iff`, `digitalDist_eq_zero_iff`,
  `digitalDist_self`, `digitalDist_comm`.
- **Calculus & invariance**: `digitalHigherDist_comp_index_le`, `digitalHigherDist_perm`,
  `digitalHigherDist_congr`, `digitalDist_congr`, `digitalHigherDist_comp_left_le`,
  `digitalHigherDist_comp_right_const_le`, `digitalHigherDist_comp_right_le`,
  `digitalDist_comp_left_le`, `digitalDist_comp_right_le`,
  `digitalHigherDist_eq_of_homotopyEquiv`, `digitalHigherDist_le_of_digitalDominates_right`,
  `digitalHigherDist_le_of_digitalDominates_left`.
- **LS-category unification**: `digitalMapCat_le_coe_iff`, `digitalMapCat_eq_zero_iff`,
  `digitalMapCat_le_digitalDist_const`, `digitalMapCat_eq_digitalDist_const`,
  `digitalCat_le_coe_iff`, `digitalCat_eq_digitalDist_id_const`, `digitalCat_eq_zero_iff`,
  `digitalHigherDist_le_digitalCat`.
- **Topological complexity & fibration identity**: `digitalMapTC_le_coe_iff`,
  `digitalDist_fst_snd_le_digitalMapTC`, `IsDigitalFibration.digitalMapTC_eq_digitalDist`,
  `digitalTC_eq_digitalDist_fst_snd`, `digitalCat_le_digitalTC`, `digitalTC_le_digitalCat_prod`,
  `digitalHigherTC_one`, `digitalHigherTC_of_ne_one`, `digitalHigherTC_two`,
  `digitalHigherDist_le_digitalHigherTC`, `digitalDomHigherMapTC_two`, `digitalDomMapTC_id`,
  `digitalDomMapTC_le_digitalDist_fst_snd`, `digitalDomMapTC_le_digitalMapTC`.
- **Borat's singleton-cover finiteness**: `digitalHigherDist_le_card_sub_one_of_finite`,
  `digitalHigherDist_lt_top_of_finite`, `digitalDist_lt_top_of_finite`.

## References

- M. Farber, *Topological Complexity of Motion Planning*, Discrete Comput. Geom. 29 (2003),
  211–221, `doi:10.1007/s00454-002-0760-9`.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, Cambridge, 2002,
  ISBN 0-521-79540-0.
- G. T. Herman, *Geometry of Digital Spaces*, Birkhäuser, Boston, 1998,
  `doi:10.1007/978-1-4612-4136-2`.
- M. İs and İ. Karaca, *The higher topological complexity in digital images*, Appl. Gen. Topol.
  21 (2020), 305–325, `doi:10.4995/agt.2020.13553`.
- R. Klette and A. Rosenfeld, *Digital Geometry: Geometric Methods for Digital Picture Analysis*,
  Morgan Kaufmann, San Francisco, CA, 2004, ISBN 1-55860-861-3.
- E. Macías-Virgós and D. Mosquera-Lois, *Homotopic distance between maps*, Math. Proc. Cambridge
  Philos. Soc. 172 (2022), 73–93, `doi:10.1017/s0305004121000116`.
- Y. B. Rudyak, *On higher analogs of topological complexity*, Topology Appl. 157 (2010),
  916–920, `doi:10.1016/j.topol.2009.12.007`.
* Melih İs, İsmet Karaca, *$m-$homotopic Distances in Digital Images*, arXiv:2408.15596 (2024)
  (source licensed under CC0 1.0).

## Tags

digital topology, homotopic distance, Lusternik-Schnirelmann category, topological complexity,
digital fibration
-/

public section

namespace SimpleGraph.Digital

open PaperLib.SimpleGraph.Digital

/-! ### 0. Private Cover-Padding and `ℕ∞` Infimum Helpers -/

section PrivateHelpers

private lemma exists_padded_cover {α : Type*} {P : Set α → Prop} {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    (h : ∃ X : Fin (q₁ + 1) → Set α, (⋃ j, X j) = Set.univ ∧ ∀ j, P (X j)) :
    ∃ Y : Fin (q₂ + 1) → Set α, (⋃ j, Y j) = Set.univ ∧ ∀ j, P (Y j) := by
  rcases h with ⟨X, hcov, hP⟩
  refine ⟨fun j ↦ X ⟨min j.val q₁, Nat.lt_succ_of_le (min_le_right _ _)⟩, ?_,
    fun j ↦ hP ⟨min j.val q₁, Nat.lt_succ_of_le (min_le_right _ _)⟩⟩
  ext a
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ a)
  have hj₀_le : j₀.val ≤ q₁ := Nat.lt_succ_iff.mp j₀.isLt
  refine ⟨⟨j₀.val, Nat.lt_succ_of_le (hj₀_le.trans hq)⟩, ?_⟩
  have hmin : (⟨min j₀.val q₁, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (q₁ + 1)) = j₀ :=
    Fin.ext (min_eq_left hj₀_le)
  rwa [hmin]

private lemma sInf_natCast_le_coe_iff {P : ℕ → Prop}
    (hmono : ∀ ⦃q₁ q₂ : ℕ⦄, P q₁ → q₁ ≤ q₂ → P q₂) {q : ℕ} :
    sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' { n : ℕ | P n }) ≤ (q : ℕ∞) ↔ P q := by
  classical
  constructor
  · intro hle
    have hne : ∃ n, P n := by
      by_contra h
      have hemp : { n : ℕ | P n } = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ h ⟨n, hn⟩
      rw [hemp, Set.image_empty, sInf_empty] at hle
      exact ENat.natCast_ne_top q (top_le_iff.mp hle)
    have hm_le : (Nat.find hne : ℕ∞) ≤ sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' { n : ℕ | P n }) :=
      le_sInf fun x hx ↦ by
        rcases hx with ⟨n, hn, rfl⟩
        exact Nat.cast_le.mpr (Nat.find_min' hne hn)
    exact hmono (Nat.find_spec hne) (Nat.cast_le.mp (hm_le.trans hle))
  · intro hq
    exact sInf_le ⟨q, hq, rfl⟩

private lemma sInf_natCast_le_sInf_natCast {P Q : ℕ → Prop} (h : ∀ q, Q q → P q) :
    sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' { n : ℕ | P n }) ≤
      sInf ((fun n : ℕ ↦ (n : ℕ∞)) '' { n : ℕ | Q n }) :=
  le_sInf fun _ ⟨q, hq, hx⟩ ↦ hx ▸ sInf_le ⟨q, h q hq, rfl⟩

private lemma digitalHomotopic_of_induce_eq_univ {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {S : Set A} (hS : S = Set.univ) {h k : A → B}
    (H : DigitalHomotopic (κ.induce S) μ (fun x ↦ h x.val) (fun x ↦ k x.val)) :
    DigitalHomotopic κ μ h k :=
  H.comp_right ((digitalContinuous_id κ).subtypeMk fun _ ↦ hS ▸ Set.mem_univ _)

private lemma finOne_iUnion_eq_univ {α : Type*} {X : Fin 1 → Set α}
    (hcov : (⋃ j, X j) = Set.univ) : X 0 = Set.univ := by
  ext a
  simp only [Set.mem_univ, iff_true]
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ a)
  rwa [Subsingleton.elim j 0] at hj

end PrivateHelpers

/-! ### 1. Cover Predicates and `ℕ∞`-Valued Digital Homotopic Distance -/

section HomotopicDistanceDefs

/-- A cover of `A` by `q + 1` subsets `X 0, ..., X q` on each of which all maps `h i` are
pairwise digitally $(\kappa|_{X_j}, \mu)$-homotopic. -/
@[expose] def HasDigitalHomotopicCover {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    {n : ℕ} (h : Fin n → A → B) (q : ℕ) : Prop :=
  ∃ X : Fin (q + 1) → Set A, (⋃ j, X j) = Set.univ ∧
    ∀ (j : Fin (q + 1)) (i₁ i₂ : Fin n),
      DigitalHomotopic (κ.induce (X j)) μ (fun x ↦ h i₁ x.val) (fun x ↦ h i₂ x.val)

/-- Definitional unfolding of `SimpleGraph.Digital.HasDigitalHomotopicCover`. -/
theorem hasDigitalHomotopicCover_def {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    {n : ℕ} (h : Fin n → A → B) (q : ℕ) :
    HasDigitalHomotopicCover κ μ h q =
      (∃ X : Fin (q + 1) → Set A, (⋃ j, X j) = Set.univ ∧
        ∀ (j : Fin (q + 1)) (i₁ i₂ : Fin n),
          DigitalHomotopic (κ.induce (X j)) μ (fun x ↦ h i₁ x.val) (fun x ↦ h i₂ x.val)) := rfl

/-- Characterization of `SimpleGraph.Digital.HasDigitalHomotopicCover`. -/
@[simp, grind =] theorem hasDigitalHomotopicCover_iff {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {n : ℕ} {h : Fin n → A → B} {q : ℕ} :
    HasDigitalHomotopicCover κ μ h q ↔
      ∃ X : Fin (q + 1) → Set A, (⋃ j, X j) = Set.univ ∧
        ∀ (j : Fin (q + 1)) (i₁ i₂ : Fin n),
          DigitalHomotopic (κ.induce (X j)) μ (fun x ↦ h i₁ x.val) (fun x ↦ h i₂ x.val) := Iff.rfl

/-- Monotonicity of `HasDigitalHomotopicCover` in the cover-size parameter `q`. -/
theorem HasDigitalHomotopicCover.mono {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {n : ℕ} {h : Fin n → A → B} {q₁ q₂ : ℕ}
    (H : HasDigitalHomotopicCover κ μ h q₁) (hq : q₁ ≤ q₂) :
    HasDigitalHomotopicCover κ μ h q₂ :=
  exists_padded_cover
    (P := fun S ↦ ∀ i₁ i₂ : Fin n,
      DigitalHomotopic (κ.induce S) μ (fun x ↦ h i₁ x.val) (fun x ↦ h i₂ x.val)) hq H

/-- Higher digital homotopic distance $\mathrm{D}_{\kappa, \mu}(h_0, \dots, h_{n-1}) \in \mathbb{N}
\cup \{\infty\}$ of a tuple `h : Fin n → A → B`, defined as the `sInf` in `ℕ∞` of `q : ℕ`
admitting a `(q + 1)`-piece cover of `A` on each piece of which all `h i` are pairwise digitally
homotopic. -/
@[expose] noncomputable def digitalHigherDist {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    {n : ℕ} (h : Fin n → A → B) : ℕ∞ :=
  sInf ((fun q : ℕ ↦ (q : ℕ∞)) '' { q : ℕ | HasDigitalHomotopicCover κ μ h q })

/-- Definitional unfolding of `SimpleGraph.Digital.digitalHigherDist`. -/
theorem digitalHigherDist_def {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    {n : ℕ} (h : Fin n → A → B) :
    digitalHigherDist κ μ h =
      sInf ((fun q : ℕ ↦ (q : ℕ∞)) '' { q : ℕ | HasDigitalHomotopicCover κ μ h q }) := rfl

/-- `digitalHigherDist κ μ h ≤ q` holds iff `A` admits a `(q + 1)`-piece digital homotopic cover
for `h`. -/
theorem digitalHigherDist_le_coe_iff {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {n : ℕ} {h : Fin n → A → B} {q : ℕ} :
    digitalHigherDist κ μ h ≤ (q : ℕ∞) ↔ HasDigitalHomotopicCover κ μ h q :=
  sInf_natCast_le_coe_iff fun _ _ H hq ↦ H.mono hq

/-- Lower bound characterization of `digitalHigherDist` in `ℕ∞`. -/
theorem le_digitalHigherDist_iff {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {n : ℕ} {h : Fin n → A → B} {q : ℕ∞} :
    q ≤ digitalHigherDist κ μ h ↔
      ∀ r : ℕ, HasDigitalHomotopicCover κ μ h r → q ≤ (r : ℕ∞) := by
  simp only [digitalHigherDist_def, le_sInf_iff, Set.mem_image, Set.mem_ofPred_eq,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- `digitalHigherDist κ μ h = 0` holds iff all maps `h i` are pairwise digitally
$(\kappa, \mu)$-homotopic on `A`. -/
theorem digitalHigherDist_eq_zero_iff {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {n : ℕ} {h : Fin n → A → B} :
    digitalHigherDist κ μ h = 0 ↔ ∀ i₁ i₂ : Fin n, DigitalHomotopic κ μ (h i₁) (h i₂) := by
  rw [← nonpos_iff_eq_zero, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, digitalHigherDist_le_coe_iff]
  constructor
  · rintro ⟨X, hcov, hH⟩ i₁ i₂
    exact digitalHomotopic_of_induce_eq_univ (finOne_iUnion_eq_univ hcov) (hH 0 i₁ i₂)
  · intro hH
    exact ⟨fun _ ↦ Set.univ, Set.iUnion_const Set.univ,
      fun _ i₁ i₂ ↦ (hH i₁ i₂).restrict Set.univ⟩

/-- On an empty domain `A`, `digitalHigherDist κ μ h = 0`. -/
theorem digitalHigherDist_eq_zero_of_isEmpty {A B : Type*} [IsEmpty A]
    {κ : SimpleGraph A} {μ : SimpleGraph B} {n : ℕ} {h : Fin n → A → B} :
    digitalHigherDist κ μ h = 0 :=
  digitalHigherDist_eq_zero_iff.mpr fun _ _ ↦ digitalHomotopic_of_isEmpty

/-- Binary digital homotopic distance $\mathrm{D}_{\kappa, \mu}(h, k) \in \mathbb{N} \cup
\{\infty\}$ between two maps `h, k : A → B`. -/
@[expose] noncomputable def digitalDist {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h k : A → B) : ℕ∞ :=
  digitalHigherDist κ μ ![h, k]

/-- Definitional unfolding of `SimpleGraph.Digital.digitalDist`. -/
theorem digitalDist_def {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B) (h k : A → B) :
    digitalDist κ μ h k = digitalHigherDist κ μ ![h, k] := rfl

/-- `digitalDist κ μ h k ≤ q` holds iff `A` can be covered by `q + 1` subsets on each of which
`h` and `k` are digitally homotopic. -/
theorem digitalDist_le_coe_iff {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h k : A → B} {q : ℕ} :
    digitalDist κ μ h k ≤ (q : ℕ∞) ↔
      ∃ X : Fin (q + 1) → Set A, (⋃ j, X j) = Set.univ ∧
        ∀ j : Fin (q + 1),
          DigitalHomotopic (κ.induce (X j)) μ (fun x ↦ h x.val) (fun x ↦ k x.val) := by
  rw [digitalDist_def, digitalHigherDist_le_coe_iff, hasDigitalHomotopicCover_iff]
  refine ⟨fun ⟨X, hcov, hH⟩ ↦ ⟨X, hcov, fun j ↦ hH j 0 1⟩,
    fun ⟨X, hcov, hH⟩ ↦ ⟨X, hcov, fun j i₁ i₂ ↦ ?_⟩⟩
  fin_cases i₁ <;> fin_cases i₂
  · exact DigitalHomotopic.refl (hH j).digitalContinuous_left
  · exact hH j
  · exact (hH j).symm
  · exact DigitalHomotopic.refl (hH j).digitalContinuous_right

/-- `digitalDist κ μ h k = 0` holds iff `h` and `k` are digitally $(\kappa, \mu)$-homotopic. -/
theorem digitalDist_eq_zero_iff {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h k : A → B} :
    digitalDist κ μ h k = 0 ↔ DigitalHomotopic κ μ h k := by
  rw [← nonpos_iff_eq_zero, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, digitalDist_le_coe_iff]
  constructor
  · rintro ⟨X, hcov, hH⟩
    exact digitalHomotopic_of_induce_eq_univ (finOne_iUnion_eq_univ hcov) (hH 0)
  · intro hH
    exact ⟨fun _ ↦ Set.univ, Set.iUnion_const Set.univ, fun _ ↦ hH.restrict Set.univ⟩

/-- The digital homotopic distance from a digitally continuous map `h` to itself is `0`. -/
theorem digitalDist_self {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B} {h : A → B}
    (hh : DigitalContinuous κ μ h) : digitalDist κ μ h h = 0 :=
  digitalDist_eq_zero_iff.mpr (DigitalHomotopic.refl hh)

/-- Symmetry of binary digital homotopic distance: `digitalDist κ μ h k = digitalDist κ μ k h`. -/
theorem digitalDist_comm {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B} {h k : A → B} :
    digitalDist κ μ h k = digitalDist κ μ k h := by
  have hle : ∀ {f g : A → B}, digitalDist κ μ f g ≤ digitalDist κ μ g f := fun {f g} ↦
    sInf_natCast_le_sInf_natCast fun _ hr ↦ by
      obtain ⟨X, hcov, hH⟩ := digitalDist_le_coe_iff.mp (digitalHigherDist_le_coe_iff.mpr hr)
      exact digitalHigherDist_le_coe_iff.mp
        (digitalDist_le_coe_iff.mpr ⟨X, hcov, fun j ↦ (hH j).symm⟩)
  exact le_antisymm hle hle

end HomotopicDistanceDefs

/-! ### 2. Calculus of Digital Homotopic Distance -/

section HomotopicDistanceCalculus

/-- Reindexing a tuple `h : Fin n → A → B` along `f : Fin k → Fin n` cannot increase
`digitalHigherDist`. -/
theorem digitalHigherDist_comp_index_le {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {k n : ℕ} (h : Fin n → A → B) (f : Fin k → Fin n) :
    digitalHigherDist κ μ (h ∘ f) ≤ digitalHigherDist κ μ h :=
  sInf_natCast_le_sInf_natCast fun _ ⟨X, hcov, hH⟩ ↦
    ⟨X, hcov, fun j i₁ i₂ ↦ hH j (f i₁) (f i₂)⟩

/-- Permutation invariance of `digitalHigherDist`. -/
theorem digitalHigherDist_perm {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {n : ℕ} (h : Fin n → A → B) (σ : Equiv.Perm (Fin n)) :
    digitalHigherDist κ μ (h ∘ σ) = digitalHigherDist κ μ h := by
  refine le_antisymm (digitalHigherDist_comp_index_le h σ) ?_
  simpa [Function.comp_assoc] using digitalHigherDist_comp_index_le (h ∘ σ) σ.symm

/-- Homotopy invariance of `digitalHigherDist`: componentwise digitally homotopic tuples have the
same higher digital homotopic distance. -/
theorem digitalHigherDist_congr {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {n : ℕ} {h k : Fin n → A → B} (H : ∀ i : Fin n, DigitalHomotopic κ μ (h i) (k i)) :
    digitalHigherDist κ μ h = digitalHigherDist κ μ k := by
  have hle : ∀ {f g : Fin n → A → B}, (∀ i, DigitalHomotopic κ μ (f i) (g i)) →
      digitalHigherDist κ μ g ≤ digitalHigherDist κ μ f := fun Hfg ↦
    sInf_natCast_le_sInf_natCast fun _ ⟨X, hcov, hX⟩ ↦
      ⟨X, hcov, fun j i₁ i₂ ↦
        ((Hfg i₁).symm.restrict (X j)).trans ((hX j i₁ i₂).trans ((Hfg i₂).restrict (X j)))⟩
  exact le_antisymm (hle fun i ↦ (H i).symm) (hle H)

/-- Homotopy invariance of binary `digitalDist`. -/
theorem digitalDist_congr {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h₁ h₂ k₁ k₂ : A → B} (Hh : DigitalHomotopic κ μ h₁ h₂) (Hk : DigitalHomotopic κ μ k₁ k₂) :
    digitalDist κ μ h₁ k₁ = digitalDist κ μ h₂ k₂ :=
  digitalHigherDist_congr fun i ↦ by fin_cases i <;> assumption

/-- Post-composition inequality for `digitalHigherDist`: if `α : Fin n → B → C` is a tuple of
pairwise digitally homotopic maps, then
`digitalHigherDist κ ν (fun i ↦ α i ∘ h i) ≤ digitalHigherDist κ μ h`. -/
theorem digitalHigherDist_comp_left_le {A B C : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {ν : SimpleGraph C} {n : ℕ} {α : Fin n → B → C} {h : Fin n → A → B}
    (hα : ∀ i₁ i₂ : Fin n, DigitalHomotopic μ ν (α i₁) (α i₂)) :
    digitalHigherDist κ ν (fun i ↦ α i ∘ h i) ≤ digitalHigherDist κ μ h :=
  sInf_natCast_le_sInf_natCast fun _ ⟨X, hcov, hH⟩ ↦
    ⟨X, hcov, fun j i₁ i₂ ↦ (hα i₁ i₂).comp (hH j i₁ i₂)⟩

/-- Pre-composition inequality for `digitalHigherDist` with a single digitally continuous map
`β : C → A`. -/
theorem digitalHigherDist_comp_right_const_le {A B C : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {ν : SimpleGraph C} {n : ℕ} {h : Fin n → A → B} {β : C → A}
    (hβ : DigitalContinuous ν κ β) :
    digitalHigherDist ν μ (fun i ↦ h i ∘ β) ≤ digitalHigherDist κ μ h :=
  sInf_natCast_le_sInf_natCast fun _ ⟨X, hcov, hH⟩ ↦ by
    refine ⟨fun j ↦ β ⁻¹' X j, ?_, fun j i₁ i₂ ↦ ?_⟩
    · rw [← Set.preimage_iUnion, hcov, Set.preimage_univ]
    · exact (hH j i₁ i₂).comp_right ((hβ.restrict (β ⁻¹' X j)).subtypeMk fun c ↦ c.property)

/-- Pre-composition inequality for `digitalHigherDist`: if each `h i` is digitally continuous and
`β : Fin n → C → A` is a tuple of pairwise digitally homotopic maps, then
`digitalHigherDist ν μ (fun i ↦ h i ∘ β i) ≤ digitalHigherDist κ μ h`. -/
theorem digitalHigherDist_comp_right_le {A B C : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {ν : SimpleGraph C} {n : ℕ} {h : Fin n → A → B} {β : Fin n → C → A}
    (hh : ∀ i : Fin n, DigitalContinuous κ μ (h i))
    (hβ : ∀ i₁ i₂ : Fin n, DigitalHomotopic ν κ (β i₁) (β i₂)) :
    digitalHigherDist ν μ (fun i ↦ h i ∘ β i) ≤ digitalHigherDist κ μ h := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : digitalHigherDist ν μ (fun i : Fin 0 ↦ h i ∘ β i) = 0 :=
      digitalHigherDist_eq_zero_iff.mpr fun i ↦ Fin.elim0 i
    rw [h0]; exact bot_le
  · let i₀ : Fin n := ⟨0, hn⟩
    rw [digitalHigherDist_congr fun i ↦ (hβ i i₀).comp_left (hh i)]
    exact digitalHigherDist_comp_right_const_le (hβ i₀ i₀).digitalContinuous_left

/-- Post-composition inequality for binary `digitalDist`. -/
theorem digitalDist_comp_left_le {A B C : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {ν : SimpleGraph C} {α : B → C} {h k : A → B} (hα : DigitalContinuous μ ν α) :
    digitalDist κ ν (α ∘ h) (α ∘ k) ≤ digitalDist κ μ h k := by
  have heq : (![α ∘ h, α ∘ k] : Fin 2 → A → C) = fun i ↦ α ∘ ![h, k] i := by
    ext i a; fin_cases i <;> rfl
  rw [digitalDist_def, digitalDist_def, heq]
  exact digitalHigherDist_comp_left_le fun _ _ ↦ DigitalHomotopic.refl hα

/-- Pre-composition inequality for binary `digitalDist`. -/
theorem digitalDist_comp_right_le {A B C : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {ν : SimpleGraph C} {h k : A → B} {β : C → A} (hβ : DigitalContinuous ν κ β) :
    digitalDist ν μ (h ∘ β) (k ∘ β) ≤ digitalDist κ μ h k := by
  have heq : (![h ∘ β, k ∘ β] : Fin 2 → C → B) = fun i ↦ ![h, k] i ∘ β := by
    ext i c; fin_cases i <;> rfl
  rw [digitalDist_def, digitalDist_def, heq]
  exact digitalHigherDist_comp_right_const_le hβ

/-- Homotopy-equivalence square invariance of `digitalHigherDist`: if `ω₁ : μ ≃ₕ μ'` and
`ω₂ : κ' ≃ₕ κ` are digital homotopy equivalences with `ω₁ ∘ h i ∘ ω₂ ≃ k i` for all `i`, then
`digitalHigherDist κ μ h = digitalHigherDist κ' μ' k`. -/
theorem digitalHigherDist_eq_of_homotopyEquiv {A A' B B' : Type*}
    {κ : SimpleGraph A} {κ' : SimpleGraph A'} {μ : SimpleGraph B} {μ' : SimpleGraph B'}
    {n : ℕ} {h : Fin n → A → B} {k : Fin n → A' → B'}
    (ω₁ : DigitalHomotopyEquiv μ μ') (ω₂ : DigitalHomotopyEquiv κ' κ)
    (hh : ∀ i : Fin n, DigitalContinuous κ μ (h i))
    (hsq : ∀ i : Fin n, DigitalHomotopic κ' μ' (ω₁.toFun ∘ h i ∘ ω₂.toFun) (k i)) :
    digitalHigherDist κ μ h = digitalHigherDist κ' μ' k := by
  refine le_antisymm ?_ ?_
  · have hinv (i : Fin n) : DigitalHomotopic κ μ (h i) (ω₁.invFun ∘ k i ∘ ω₂.invFun) := by
      have h1 : DigitalHomotopic κ μ (ω₁.invFun ∘ k i ∘ ω₂.invFun)
          (ω₁.invFun ∘ (ω₁.toFun ∘ h i ∘ ω₂.toFun) ∘ ω₂.invFun) :=
        ((hsq i).symm.comp_left ω₁.digitalContinuous_invFun).comp_right ω₂.digitalContinuous_invFun
      have h2 : DigitalHomotopic κ μ
          ((ω₁.invFun ∘ ω₁.toFun) ∘ (h i ∘ (ω₂.toFun ∘ ω₂.invFun))) (h i) :=
        ω₁.left_inv.comp (DigitalHomotopic.comp_left (hh i) ω₂.right_inv)
      exact (h1.trans h2).symm
    calc digitalHigherDist κ μ h
        = digitalHigherDist κ μ (fun i ↦ ω₁.invFun ∘ k i ∘ ω₂.invFun) :=
          digitalHigherDist_congr hinv
      _ ≤ digitalHigherDist κ μ' (fun i ↦ k i ∘ ω₂.invFun) :=
          digitalHigherDist_comp_left_le fun _ _ ↦ DigitalHomotopic.refl ω₁.digitalContinuous_invFun
      _ ≤ digitalHigherDist κ' μ' k :=
          digitalHigherDist_comp_right_const_le ω₂.digitalContinuous_invFun
  · calc digitalHigherDist κ' μ' k
        = digitalHigherDist κ' μ' (fun i ↦ ω₁.toFun ∘ h i ∘ ω₂.toFun) :=
          digitalHigherDist_congr fun i ↦ (hsq i).symm
      _ ≤ digitalHigherDist κ' μ (fun i ↦ h i ∘ ω₂.toFun) :=
          digitalHigherDist_comp_left_le fun _ _ ↦ DigitalHomotopic.refl ω₁.digitalContinuous_toFun
      _ ≤ digitalHigherDist κ μ h :=
          digitalHigherDist_comp_right_const_le ω₂.digitalContinuous_toFun

/-- Codomain dominance monotonicity of `digitalHigherDist`: weakening the target adjacency
`DigitalDominates μ₁ μ₂` cannot increase `digitalHigherDist`. -/
theorem digitalHigherDist_le_of_digitalDominates_right {A B : Type*} {κ : SimpleGraph A}
    {μ₁ μ₂ : SimpleGraph B} {n : ℕ} {h : Fin n → A → B} (hdom : DigitalDominates μ₁ μ₂) :
    digitalHigherDist κ μ₂ h ≤ digitalHigherDist κ μ₁ h :=
  sInf_natCast_le_sInf_natCast fun _ ⟨X, hcov, hH⟩ ↦
    ⟨X, hcov, fun j i₁ i₂ ↦ (hH j i₁ i₂).of_digitalDominates_right hdom⟩

/-- Domain dominance monotonicity of `digitalHigherDist`: strengthening the domain adjacency
`DigitalDominates κ₂ κ₁` cannot increase `digitalHigherDist`. -/
theorem digitalHigherDist_le_of_digitalDominates_left {A B : Type*} {κ₁ κ₂ : SimpleGraph A}
    {μ : SimpleGraph B} {n : ℕ} {h : Fin n → A → B} (hdom : DigitalDominates κ₂ κ₁) :
    digitalHigherDist κ₂ μ h ≤ digitalHigherDist κ₁ μ h :=
  sInf_natCast_le_sInf_natCast fun _ ⟨X, hcov, hH⟩ ↦
    ⟨X, hcov, fun j i₁ i₂ ↦ (hH j i₁ i₂).of_digitalDominates_left fun _ _ hadj ↦ hdom hadj⟩

end HomotopicDistanceCalculus

/-! ### 3. Digital LS-Category -/

section DigitalCategory

/-- A cover of `A` by `q + 1` subsets on each of which `h : A → B` is digitally
nullhomotopic. -/
@[expose] def HasDigitalCatCover {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h : A → B) (q : ℕ) : Prop :=
  ∃ X : Fin (q + 1) → Set A, (⋃ j, X j) = Set.univ ∧
    ∀ j : Fin (q + 1), DigitalNullhomotopic (κ.induce (X j)) μ (fun x ↦ h x.val)

/-- Definitional unfolding of `SimpleGraph.Digital.HasDigitalCatCover`. -/
theorem hasDigitalCatCover_def {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h : A → B) (q : ℕ) :
    HasDigitalCatCover κ μ h q =
      (∃ X : Fin (q + 1) → Set A, (⋃ j, X j) = Set.univ ∧
        ∀ j : Fin (q + 1), DigitalNullhomotopic (κ.induce (X j)) μ (fun x ↦ h x.val)) := rfl

/-- Characterization of `SimpleGraph.Digital.HasDigitalCatCover`. -/
@[simp, grind =] theorem hasDigitalCatCover_iff {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h : A → B} {q : ℕ} :
    HasDigitalCatCover κ μ h q ↔
      ∃ X : Fin (q + 1) → Set A, (⋃ j, X j) = Set.univ ∧
        ∀ j : Fin (q + 1), DigitalNullhomotopic (κ.induce (X j)) μ (fun x ↦ h x.val) := Iff.rfl

/-- Monotonicity of `HasDigitalCatCover` in the cover-size parameter `q`. -/
theorem HasDigitalCatCover.mono {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h : A → B} {q₁ q₂ : ℕ} (H : HasDigitalCatCover κ μ h q₁) (hq : q₁ ≤ q₂) :
    HasDigitalCatCover κ μ h q₂ :=
  exists_padded_cover (P := fun S ↦ DigitalNullhomotopic (κ.induce S) μ (fun x ↦ h x.val)) hq H

/-- Digital Lusternik–Schnirelmann category $\mathrm{cat}(h; \kappa, \mu) \in \mathbb{N} \cup
\{\infty\}$ of a map `h : A → B`. -/
@[expose] noncomputable def digitalMapCat {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (h : A → B) : ℕ∞ :=
  sInf ((fun q : ℕ ↦ (q : ℕ∞)) '' { q : ℕ | HasDigitalCatCover κ μ h q })

/-- Definitional unfolding of `SimpleGraph.Digital.digitalMapCat`. -/
theorem digitalMapCat_def {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B) (h : A → B) :
    digitalMapCat κ μ h =
      sInf ((fun q : ℕ ↦ (q : ℕ∞)) '' { q : ℕ | HasDigitalCatCover κ μ h q }) := rfl

/-- `digitalMapCat κ μ h ≤ q` holds iff `A` admits a `(q + 1)`-piece `h`-categorical cover. -/
theorem digitalMapCat_le_coe_iff {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h : A → B} {q : ℕ} :
    digitalMapCat κ μ h ≤ (q : ℕ∞) ↔ HasDigitalCatCover κ μ h q :=
  sInf_natCast_le_coe_iff fun _ _ H hq ↦ H.mono hq

/-- `digitalMapCat κ μ h = 0` holds iff `h` is digitally $(\kappa, \mu)$-nullhomotopic. -/
theorem digitalMapCat_eq_zero_iff {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h : A → B} :
    digitalMapCat κ μ h = 0 ↔ DigitalNullhomotopic κ μ h := by
  rw [← nonpos_iff_eq_zero, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, digitalMapCat_le_coe_iff]
  constructor
  · rintro ⟨X, hcov, hH⟩
    rcases hH 0 with ⟨c, Hc⟩
    exact ⟨c, digitalHomotopic_of_induce_eq_univ (finOne_iUnion_eq_univ hcov) Hc⟩
  · rintro ⟨c, Hc⟩
    exact ⟨fun _ ↦ Set.univ, Set.iUnion_const Set.univ, fun _ ↦ ⟨c, Hc.restrict Set.univ⟩⟩

/-- Unconditional upper bound `digitalMapCat κ μ h ≤ digitalDist κ μ h (Function.const A c)`. -/
theorem digitalMapCat_le_digitalDist_const {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h : A → B} (c : B) :
    digitalMapCat κ μ h ≤ digitalDist κ μ h (Function.const A c) := by
  rw [digitalDist_def, le_digitalHigherDist_iff]
  intro r hr
  obtain ⟨X, hcov, hH⟩ := digitalDist_le_coe_iff.mp (digitalHigherDist_le_coe_iff.mpr hr)
  exact digitalMapCat_le_coe_iff.mpr ⟨X, hcov, fun j ↦ ⟨c, hH j⟩⟩

/-- Into a preconnected target `μ`, `digitalMapCat κ μ h` equals
`digitalDist κ μ h (Function.const A c)` for any `c : B`. -/
theorem digitalMapCat_eq_digitalDist_const {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h : A → B} (hconn : μ.Preconnected) (c : B) :
    digitalMapCat κ μ h = digitalDist κ μ h (Function.const A c) := by
  refine le_antisymm (digitalMapCat_le_digitalDist_const c) ?_
  refine le_sInf fun x hx ↦ ?_
  rcases hx with ⟨r, ⟨X, hcov, hH⟩, rfl⟩
  refine digitalDist_le_coe_iff.mpr ⟨X, hcov, fun j ↦ ?_⟩
  rcases hH j with ⟨c_j, Hc⟩
  exact Hc.trans (digitalHomotopic_const_of_preconnected hconn)

/-- Digital Lusternik–Schnirelmann category $\mathrm{cat}(A, \kappa) \in \mathbb{N} \cup \{\infty\}$
of a digital image `(A, κ)`. -/
@[expose] noncomputable def digitalCat {A : Type*} (κ : SimpleGraph A) : ℕ∞ :=
  digitalMapCat κ κ id

/-- Definitional unfolding of `SimpleGraph.Digital.digitalCat`. -/
theorem digitalCat_def {A : Type*} (κ : SimpleGraph A) :
    digitalCat κ = digitalMapCat κ κ id := rfl

/-- `digitalCat κ ≤ q` holds iff `A` admits a `(q + 1)`-piece cover by subsets whose inclusions
into `(A, κ)` are digitally nullhomotopic. -/
theorem digitalCat_le_coe_iff {A : Type*} {κ : SimpleGraph A} {q : ℕ} :
    digitalCat κ ≤ (q : ℕ∞) ↔ HasDigitalCatCover κ κ id q :=
  digitalMapCat_le_coe_iff

/-- On a preconnected digital image `(A, κ)`, `digitalCat κ` equals
`digitalDist κ κ id (Function.const A c)` for any `c : A`. -/
theorem digitalCat_eq_digitalDist_id_const {A : Type*} {κ : SimpleGraph A}
    (hconn : κ.Preconnected) (c : A) :
    digitalCat κ = digitalDist κ κ id (Function.const A c) :=
  digitalMapCat_eq_digitalDist_const hconn c

/-- `digitalCat κ = 0` holds iff `(A, κ)` is digitally contractible. -/
theorem digitalCat_eq_zero_iff {A : Type*} {κ : SimpleGraph A} :
    digitalCat κ = 0 ↔ DigitalContractible κ :=
  digitalMapCat_eq_zero_iff

/-- Upper bound `digitalHigherDist κ μ h ≤ digitalCat κ` for digitally continuous maps into a
preconnected target `μ`. -/
theorem digitalHigherDist_le_digitalCat {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {n : ℕ} {h : Fin n → A → B} (hconn : μ.Preconnected)
    (hh : ∀ i : Fin n, DigitalContinuous κ μ (h i)) :
    digitalHigherDist κ μ h ≤ digitalCat κ :=
  sInf_natCast_le_sInf_natCast fun _ ⟨X, hcov, hH⟩ ↦ by
    refine ⟨X, hcov, fun j i₁ i₂ ↦ ?_⟩
    rcases hH j with ⟨c, Hc⟩
    have h₁ : DigitalHomotopic (κ.induce (X j)) μ (fun x ↦ h i₁ x.val)
        (Function.const (X j) (h i₁ c)) := Hc.comp_left (hh i₁)
    have h₂ : DigitalHomotopic (κ.induce (X j)) μ (fun x ↦ h i₂ x.val)
        (Function.const (X j) (h i₂ c)) := Hc.comp_left (hh i₂)
    exact (h₁.trans (digitalHomotopic_const_of_preconnected hconn)).trans h₂.symm

end DigitalCategory

/-! ### 4. Digital Topological Complexity and Fibration Comparison -/

section DigitalTopologicalComplexity

/-- A cover of `E × B` by `q + 1` subsets on each of which `digitalMapPathEndpoints κ h z` admits
a digitally continuous homotopy section for some step count `z : ℕ`. -/
@[expose] def HasDigitalMapTCCover {E B : Type*} (κ : SimpleGraph E) (μ : SimpleGraph B)
    (h : E → B) (q : ℕ) : Prop :=
  ∃ X : Fin (q + 1) → Set (E × B), (⋃ j, X j) = Set.univ ∧
    ∀ j : Fin (q + 1), ∃ (z : ℕ) (s : X j → DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ))
    κ),
      DigitalContinuous ((κ ⊠ μ).induce (X j))
        (digitalFnGraph (digitalIntervalGraph 0 (z : ℤ)) κ) s ∧
      DigitalHomotopic ((κ ⊠ μ).induce (X j)) (κ ⊠ μ)
        (fun x ↦ digitalMapPathEndpoints κ h z (s x)) Subtype.val

/-- Definitional unfolding of `SimpleGraph.Digital.HasDigitalMapTCCover`. -/
theorem hasDigitalMapTCCover_def {E B : Type*} (κ : SimpleGraph E) (μ : SimpleGraph B)
    (h : E → B) (q : ℕ) :
    HasDigitalMapTCCover κ μ h q =
      (∃ X : Fin (q + 1) → Set (E × B), (⋃ j, X j) = Set.univ ∧
        ∀ j : Fin (q + 1), ∃ (z : ℕ) (s : X j → DigitalContinuousMap (digitalIntervalGraph 0 (z :
        ℤ)) κ),
          DigitalContinuous ((κ ⊠ μ).induce (X j))
            (digitalFnGraph (digitalIntervalGraph 0 (z : ℤ)) κ) s ∧
          DigitalHomotopic ((κ ⊠ μ).induce (X j)) (κ ⊠ μ)
            (fun x ↦ digitalMapPathEndpoints κ h z (s x)) Subtype.val) := rfl

/-- Characterization of `SimpleGraph.Digital.HasDigitalMapTCCover`. -/
@[simp, grind =] theorem hasDigitalMapTCCover_iff {E B : Type*} {κ : SimpleGraph E}
    {μ : SimpleGraph B} {h : E → B} {q : ℕ} :
    HasDigitalMapTCCover κ μ h q ↔
      ∃ X : Fin (q + 1) → Set (E × B), (⋃ j, X j) = Set.univ ∧
        ∀ j : Fin (q + 1), ∃ (z : ℕ) (s : X j → DigitalContinuousMap (digitalIntervalGraph 0 (z :
        ℤ)) κ),
          DigitalContinuous ((κ ⊠ μ).induce (X j))
            (digitalFnGraph (digitalIntervalGraph 0 (z : ℤ)) κ) s ∧
          DigitalHomotopic ((κ ⊠ μ).induce (X j)) (κ ⊠ μ)
            (fun x ↦ digitalMapPathEndpoints κ h z (s x)) Subtype.val := Iff.rfl

/-- Monotonicity of `HasDigitalMapTCCover` in the cover-size parameter `q`. -/
theorem HasDigitalMapTCCover.mono {E B : Type*} {κ : SimpleGraph E} {μ : SimpleGraph B}
    {h : E → B} {q₁ q₂ : ℕ} (H : HasDigitalMapTCCover κ μ h q₁) (hq : q₁ ≤ q₂) :
    HasDigitalMapTCCover κ μ h q₂ :=
  exists_padded_cover
    (P := fun S ↦ ∃ (z : ℕ) (s : S → DigitalContinuousMap (digitalIntervalGraph 0 (z : ℤ)) κ),
      DigitalContinuous ((κ ⊠ μ).induce S)
        (digitalFnGraph (digitalIntervalGraph 0 (z : ℤ)) κ) s ∧
      DigitalHomotopic ((κ ⊠ μ).induce S) (κ ⊠ μ)
        (fun x ↦ digitalMapPathEndpoints κ h z (s x)) Subtype.val) hq H

/-- Pavešić sectional digital topological complexity $\mathrm{TC}(h; \kappa, \mu) \in \mathbb{N}
\cup \{\infty\}$ of a map `h : E → B`. -/
@[expose] noncomputable def digitalMapTC {E B : Type*} (κ : SimpleGraph E) (μ : SimpleGraph B)
    (h : E → B) : ℕ∞ :=
  sInf ((fun q : ℕ ↦ (q : ℕ∞)) '' { q : ℕ | HasDigitalMapTCCover κ μ h q })

/-- Definitional unfolding of `SimpleGraph.Digital.digitalMapTC`. -/
theorem digitalMapTC_def {E B : Type*} (κ : SimpleGraph E) (μ : SimpleGraph B) (h : E → B) :
    digitalMapTC κ μ h =
      sInf ((fun q : ℕ ↦ (q : ℕ∞)) '' { q : ℕ | HasDigitalMapTCCover κ μ h q }) := rfl

/-- `digitalMapTC κ μ h ≤ q` holds iff `E × B` admits a `(q + 1)`-piece homotopy-section cover
for `digitalMapPathEndpoints κ h`. -/
theorem digitalMapTC_le_coe_iff {E B : Type*} {κ : SimpleGraph E} {μ : SimpleGraph B}
    {h : E → B} {q : ℕ} :
    digitalMapTC κ μ h ≤ (q : ℕ∞) ↔ HasDigitalMapTCCover κ μ h q :=
  sInf_natCast_le_coe_iff fun _ _ H hq ↦ H.mono hq

/-- Lower bound `digitalDist (κ ⊠ μ) μ (h ∘ Prod.fst) Prod.snd ≤ digitalMapTC κ μ h` for every
digitally $(\kappa, \mu)$-continuous map `h`. -/
theorem digitalDist_fst_snd_le_digitalMapTC {E B : Type*} {κ : SimpleGraph E} {μ : SimpleGraph B}
    {h : E → B} (hh : DigitalContinuous κ μ h) :
    digitalDist (κ ⊠ μ) μ (h ∘ Prod.fst) Prod.snd ≤ digitalMapTC κ μ h := by
  refine le_sInf fun x hx ↦ ?_
  rcases hx with ⟨r, ⟨X, hcov, hH⟩, rfl⟩
  refine digitalDist_le_coe_iff.mpr ⟨X, hcov, fun j ↦ ?_⟩
  rcases hH j with ⟨z, s, hs, hsec⟩
  have h1 : DigitalHomotopic ((κ ⊠ μ).induce (X j)) μ
      (fun x ↦ h x.val.1) (fun x ↦ h ((s x) (digitalIntervalZero z))) :=
    (hsec.comp_left (digitalContinuous_fst κ μ)).symm.comp_left hh
  have h2 : DigitalHomotopic ((κ ⊠ μ).induce (X j)) μ
      (fun x ↦ h ((s x) (digitalIntervalZero z))) (fun x ↦ h ((s x) (digitalIntervalEnd z))) :=
    (digitalHomotopic_endpoints_of_pathMap hs).comp_left hh
  have h3 : DigitalHomotopic ((κ ⊠ μ).induce (X j)) μ
      (fun x ↦ h ((s x) (digitalIntervalEnd z))) (fun x ↦ x.val.2) :=
    hsec.comp_left (digitalContinuous_snd κ μ)
  exact h1.trans (h2.trans h3)

/-- **Fibration identity for Pavešić digital topological complexity**: for every digital fibration
`IsDigitalFibration κ μ h`, `digitalMapTC κ μ h` equals
`digitalDist (κ ⊠ μ) μ (h ∘ Prod.fst) Prod.snd`. -/
theorem IsDigitalFibration.digitalMapTC_eq_digitalDist {E B : Type*} {κ : SimpleGraph E}
    {μ : SimpleGraph B} {h : E → B} (hf : IsDigitalFibration κ μ h) :
    digitalMapTC κ μ h = digitalDist (κ ⊠ μ) μ (h ∘ Prod.fst) Prod.snd := by
  refine le_antisymm ?_ (digitalDist_fst_snd_le_digitalMapTC hf.digitalContinuous)
  rw [digitalDist_def, le_digitalHigherDist_iff]
  intro r hr
  obtain ⟨X, hcov, hH⟩ := digitalDist_le_coe_iff.mp (digitalHigherDist_le_coe_iff.mpr hr)
  refine digitalMapTC_le_coe_iff.mpr ⟨X, hcov, fun j ↦ ?_⟩
  rcases hH j with ⟨z, K, hK, h0, hz⟩
  obtain ⟨K', hK', hproj, hinit⟩ :=
    hf.hasDigitalHLP ((κ ⊠ μ).induce (X j)) z (fun x : X j ↦ x.val.1) K
      ((digitalContinuous_fst κ μ).restrict (X j)) hK (fun x ↦ (h0 x).symm)
  let K'm : DigitalContinuousMap (((κ ⊠ μ).induce (X j)) ⊠ digitalIntervalGraph 0 (z : ℤ)) κ :=
    ⟨K', hK'⟩
  refine ⟨z, DigitalContinuousMap.curry K'm,
    (DigitalContinuousMap.curry K'm).digitalContinuous, ?_⟩
  have heq :
      (fun x : X j ↦ digitalMapPathEndpoints κ h z (DigitalContinuousMap.curry K'm x)) =
        Subtype.val := by
    ext x
    · exact hinit x
    · exact (hproj (x, digitalIntervalEnd z)).trans (hz x)
  exact DigitalHomotopic.of_eq
    ((digitalContinuous_digitalMapPathEndpoints hf.digitalContinuous z).comp
      (DigitalContinuousMap.curry K'm).digitalContinuous) heq

/-- Farber's digital topological complexity $\mathrm{TC}(A, \kappa) \in \mathbb{N} \cup \{\infty\}$
of a digital image `(A, κ)`. -/
@[expose] noncomputable def digitalTC {A : Type*} (κ : SimpleGraph A) : ℕ∞ :=
  digitalMapTC κ κ id

/-- Definitional unfolding of `SimpleGraph.Digital.digitalTC`. -/
theorem digitalTC_def {A : Type*} (κ : SimpleGraph A) :
    digitalTC κ = digitalMapTC κ κ id := rfl

/-- `digitalTC κ` equals the binary digital homotopic distance between the two projections
`Prod.fst, Prod.snd : A × A → A` out of `κ ⊠ κ`. -/
theorem digitalTC_eq_digitalDist_fst_snd {A : Type*} {κ : SimpleGraph A} :
    digitalTC κ = digitalDist (κ ⊠ κ) κ Prod.fst Prod.snd :=
  (isDigitalFibration_id κ).digitalMapTC_eq_digitalDist

/-- On any nonempty digital image `(A, κ)`, `digitalCat κ ≤ digitalTC κ`. -/
theorem digitalCat_le_digitalTC {A : Type*} [Nonempty A] {κ : SimpleGraph A} :
    digitalCat κ ≤ digitalTC κ := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  calc digitalCat κ
      ≤ digitalDist κ κ id (Function.const A a₀) := digitalMapCat_le_digitalDist_const a₀
    _ = digitalDist κ κ (Prod.fst ∘ fun a ↦ (a, a₀)) (Prod.snd ∘ fun a ↦ (a, a₀)) := rfl
    _ ≤ digitalDist (κ ⊠ κ) κ Prod.fst Prod.snd :=
        digitalDist_comp_right_le ((digitalContinuous_id κ).prodMk (digitalContinuous_const κ κ a₀))
    _ = digitalTC κ := digitalTC_eq_digitalDist_fst_snd.symm

/-- On any preconnected digital image `(A, κ)`, `digitalTC κ ≤ digitalCat (κ ⊠ κ)`. -/
theorem digitalTC_le_digitalCat_prod {A : Type*} {κ : SimpleGraph A} (hconn : κ.Preconnected) :
    digitalTC κ ≤ digitalCat (κ ⊠ κ) := by
  rw [digitalTC_eq_digitalDist_fst_snd, digitalDist_def]
  exact digitalHigherDist_le_digitalCat hconn fun i ↦ by
    fin_cases i
    · exact digitalContinuous_fst κ κ
    · exact digitalContinuous_snd κ κ

/-- Higher digital topological complexity $n\text{-}\mathrm{TC}(A, \kappa) \in \mathbb{N} \cup
\{\infty\}$, with the convention `digitalHigherTC 1 κ = 1` and
`digitalHigherTC n κ = digitalHigherDist (strongPi fun _ : Fin n ↦ κ) κ (fun i x ↦ x i)` for
`n ≠ 1`. -/
@[expose] noncomputable def digitalHigherTC (n : ℕ) {A : Type*} (κ : SimpleGraph A) : ℕ∞ :=
  if n = 1 then 1 else digitalHigherDist (strongPi fun _ : Fin n ↦ κ) κ (fun i x ↦ x i)

/-- Definitional unfolding of `SimpleGraph.Digital.digitalHigherTC`. -/
theorem digitalHigherTC_def (n : ℕ) {A : Type*} (κ : SimpleGraph A) :
    digitalHigherTC n κ =
      if n = 1 then 1 else digitalHigherDist (strongPi fun _ : Fin n ↦ κ) κ (fun i x ↦ x i) := rfl

/-- Normalization of `digitalHigherTC` at `n = 1`: `digitalHigherTC 1 κ = 1`. -/
@[simp] theorem digitalHigherTC_one {A : Type*} (κ : SimpleGraph A) :
    digitalHigherTC 1 κ = 1 := by
  simp only [digitalHigherTC_def, ↓reduceIte]

/-- Evaluation of `digitalHigherTC n κ` for `n ≠ 1`. -/
theorem digitalHigherTC_of_ne_one {n : ℕ} (hn : n ≠ 1) {A : Type*} (κ : SimpleGraph A) :
    digitalHigherTC n κ = digitalHigherDist (strongPi fun _ : Fin n ↦ κ) κ (fun i x ↦ x i) := by
  simp only [digitalHigherTC_def, hn, ↓reduceIte]

private lemma digitalHigherDist_strongPi_finTwo {E B : Type*} (κ : SimpleGraph E)
    (μ : SimpleGraph B) (h : E → B) :
    digitalHigherDist (strongPi fun _ : Fin 2 ↦ κ) μ (fun i x ↦ h (x i)) =
      digitalDist (κ ⊠ κ) μ (h ∘ Prod.fst) (h ∘ Prod.snd) := by
  rw [digitalDist_def]
  let e := strongPiFinTwoIso κ
  refine le_antisymm ?_ ?_
  · have h1 : (fun (i : Fin 2) (x : Fin 2 → E) ↦ h (x i)) =
        fun i ↦ ![h ∘ Prod.fst, h ∘ Prod.snd] i ∘ e := by
      ext i x; fin_cases i <;> rfl
    rw [h1]
    exact digitalHigherDist_comp_right_const_le (Iso.digitalContinuous e)
  · have h2 : (![h ∘ Prod.fst, h ∘ Prod.snd] : Fin 2 → E × E → B) =
        fun i ↦ (fun j (x : Fin 2 → E) ↦ h (x j)) i ∘ e.symm := by
      ext i p; fin_cases i <;> rfl
    rw [h2]
    exact digitalHigherDist_comp_right_const_le (Iso.digitalContinuous_symm e)

/-- For `n = 2`, `digitalHigherTC 2 κ` coincides with Farber's `digitalTC κ`. -/
theorem digitalHigherTC_two {A : Type*} (κ : SimpleGraph A) :
    digitalHigherTC 2 κ = digitalTC κ := by
  rw [digitalHigherTC_of_ne_one (by decide), digitalTC_eq_digitalDist_fst_snd]
  exact digitalHigherDist_strongPi_finTwo κ κ id

/-- Universal upper bound `digitalHigherDist κ μ h ≤ digitalHigherTC n μ` for every `n`-tuple of
digitally $(\kappa, \mu)$-continuous maps. -/
theorem digitalHigherDist_le_digitalHigherTC {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {n : ℕ} {h : Fin n → A → B} (hh : ∀ i : Fin n, DigitalContinuous κ μ (h i)) :
    digitalHigherDist κ μ h ≤ digitalHigherTC n μ := by
  by_cases hn : n = 1
  · subst hn
    have h0 : digitalHigherDist κ μ h = 0 :=
      digitalHigherDist_eq_zero_iff.mpr fun i₁ i₂ ↦ by
        rw [Subsingleton.elim i₁ i₂]; exact DigitalHomotopic.refl (hh i₂)
    rw [h0, digitalHigherTC_one]
    exact bot_le
  · rw [digitalHigherTC_of_ne_one hn]
    exact digitalHigherDist_comp_right_const_le (h := fun i x ↦ x i) (digitalContinuous_piMk hh)

/-- Higher domain fiberwise complexity $n\text{-}\mathrm{TC}^{\mathrm{dom}}(h) \in \mathbb{N} \cup
\{\infty\}$ of a map `h : E → B`. -/
@[expose] noncomputable def digitalDomHigherMapTC (n : ℕ) {E B : Type*}
    (κ : SimpleGraph E) (μ : SimpleGraph B) (h : E → B) : ℕ∞ :=
  digitalHigherDist (strongPi fun _ : Fin n ↦ κ) μ (fun i x ↦ h (x i))

/-- Definitional unfolding of `SimpleGraph.Digital.digitalDomHigherMapTC`. -/
theorem digitalDomHigherMapTC_def (n : ℕ) {E B : Type*}
    (κ : SimpleGraph E) (μ : SimpleGraph B) (h : E → B) :
    digitalDomHigherMapTC n κ μ h =
      digitalHigherDist (strongPi fun _ : Fin n ↦ κ) μ (fun i x ↦ h (x i)) := rfl

/-- Binary domain fiberwise complexity $\mathrm{TC}^{\mathrm{dom}}(h) \in \mathbb{N} \cup
\{\infty\}$ of a map `h : E → B`. -/
@[expose] noncomputable def digitalDomMapTC {E B : Type*} (κ : SimpleGraph E) (μ : SimpleGraph B)
    (h : E → B) : ℕ∞ :=
  digitalDist (κ ⊠ κ) μ (h ∘ Prod.fst) (h ∘ Prod.snd)

/-- Definitional unfolding of `SimpleGraph.Digital.digitalDomMapTC`. -/
theorem digitalDomMapTC_def {E B : Type*} (κ : SimpleGraph E) (μ : SimpleGraph B) (h : E → B) :
    digitalDomMapTC κ μ h = digitalDist (κ ⊠ κ) μ (h ∘ Prod.fst) (h ∘ Prod.snd) := rfl

/-- For `n = 2`, `digitalDomHigherMapTC 2 κ μ h` coincides with `digitalDomMapTC κ μ h`. -/
theorem digitalDomHigherMapTC_two {E B : Type*} (κ : SimpleGraph E) (μ : SimpleGraph B)
    (h : E → B) :
    digitalDomHigherMapTC 2 κ μ h = digitalDomMapTC κ μ h :=
  digitalHigherDist_strongPi_finTwo κ μ h

/-- For the identity map `id`, `digitalDomMapTC κ κ id` coincides with `digitalTC κ`. -/
theorem digitalDomMapTC_id {E : Type*} (κ : SimpleGraph E) :
    digitalDomMapTC κ κ id = digitalTC κ :=
  digitalTC_eq_digitalDist_fst_snd.symm

/-- Comparison `digitalDomMapTC κ μ h ≤ digitalDist (κ ⊠ μ) μ (h ∘ Prod.fst) Prod.snd` for every
digitally $(\kappa, \mu)$-continuous map `h`. -/
theorem digitalDomMapTC_le_digitalDist_fst_snd {E B : Type*} {κ : SimpleGraph E}
    {μ : SimpleGraph B} {h : E → B} (hh : DigitalContinuous κ μ h) :
    digitalDomMapTC κ μ h ≤ digitalDist (κ ⊠ μ) μ (h ∘ Prod.fst) Prod.snd := by
  rw [digitalDomMapTC_def]
  exact digitalDist_comp_right_le (h := h ∘ Prod.fst) (k := Prod.snd)
    ((digitalContinuous_id κ).prodMap hh)

/-- Comparison `digitalDomMapTC κ μ h ≤ digitalMapTC κ μ h` for every digital fibration
`IsDigitalFibration κ μ h`. -/
theorem digitalDomMapTC_le_digitalMapTC {E B : Type*} {κ : SimpleGraph E} {μ : SimpleGraph B}
    {h : E → B} (hf : IsDigitalFibration κ μ h) :
    digitalDomMapTC κ μ h ≤ digitalMapTC κ μ h :=
  hf.digitalMapTC_eq_digitalDist ▸ digitalDomMapTC_le_digitalDist_fst_snd hf.digitalContinuous

end DigitalTopologicalComplexity

/-! ### 5. Borat's Finiteness Theorem -/

section Finiteness

/-- Quantitative singleton-cover bound: on a nonempty finite domain `A` into a preconnected target
`μ`, `digitalHigherDist κ μ h ≤ Nat.card A - 1`. -/
theorem digitalHigherDist_le_card_sub_one_of_finite {A B : Type*} [Nonempty A] [Finite A]
    {κ : SimpleGraph A} {μ : SimpleGraph B} {n : ℕ} {h : Fin n → A → B}
    (hconn : μ.Preconnected) :
    digitalHigherDist κ μ h ≤ ((Nat.card A - 1 : ℕ) : ℕ∞) := by
  have hpos : 0 < Nat.card A := Nat.card_pos
  have hsucc : Nat.card A - 1 + 1 = Nat.card A := Nat.sub_add_cancel hpos
  let e : Fin (Nat.card A - 1 + 1) ≃ A :=
    (Finite.equivFinOfCardEq hsucc.symm).symm
  refine digitalHigherDist_le_coe_iff.mpr ⟨fun j ↦ {e j}, ?_, fun j i₁ i₂ ↦ ?_⟩
  · ext a
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact ⟨e.symm a, (e.apply_symm_apply a).symm⟩
  · have h1 : (fun x : ({e j} : Set A) ↦ h i₁ x.val) =
      Function.const ({e j} : Set A) (h i₁ (e j)) :=
      funext fun x ↦ congrArg (h i₁) x.property
    have h2 : (fun x : ({e j} : Set A) ↦ h i₂ x.val) =
        Function.const ({e j} : Set A) (h i₂ (e j)) :=
      funext fun x ↦ congrArg (h i₂) x.property
    rw [h1, h2]
    exact digitalHomotopic_const_of_preconnected hconn

/-- **Borat's finiteness theorem for higher digital homotopic distance**: on any finite domain `A`
into a preconnected target `μ`, `digitalHigherDist κ μ h < ⊤`. -/
theorem digitalHigherDist_lt_top_of_finite {A B : Type*} [Finite A]
    {κ : SimpleGraph A} {μ : SimpleGraph B} {n : ℕ} {h : Fin n → A → B}
    (hconn : μ.Preconnected) :
    digitalHigherDist κ μ h < ⊤ := by
  rcases isEmpty_or_nonempty A with _ | _
  · rw [digitalHigherDist_eq_zero_of_isEmpty]
    exact ENat.natCast_lt_top 0
  · exact lt_of_le_of_lt (digitalHigherDist_le_card_sub_one_of_finite hconn) (ENat.natCast_lt_top _)

/-- **Borat's finiteness theorem for binary digital homotopic distance**: on any finite domain `A`
into a preconnected target `μ`, `digitalDist κ μ h k < ⊤`. -/
theorem digitalDist_lt_top_of_finite {A B : Type*} [Finite A]
    {κ : SimpleGraph A} {μ : SimpleGraph B} {h k : A → B}
    (hconn : μ.Preconnected) :
    digitalDist κ μ h k < ⊤ :=
  digitalHigherDist_lt_top_of_finite hconn

end Finiteness

end SimpleGraph.Digital
