module

public import PaperLib.Topology.Baire.BanachCategory
public import Mathlib.Topology.Sets.Compacts

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Compact Bounding Boxes in Baire Space and Compact Subsets of the Rationals

This module develops pointwise dominance and compact bounding boxes in Baire space
$\mathbb{N} \to \mathbb{N}$, coordinatewise supremum bounds and the Galois insertion on
`TopologicalSpace.Compacts (ℕ → ℕ)`, and the empty-interior theorem for compact subsets of
$\mathbb{Q}$.

## Main declarations

- `Descriptive.baireCompactGraph`, `Descriptive.mem_baireCompactGraph_iff`,
  `Descriptive.isClosed_baireCompactGraph`: the pointwise dominance graph in
  $(\mathbb{N} \to \mathbb{N}) \times (\mathbb{N} \to \mathbb{N})$ and its closedness.
- `Descriptive.isClosed_Iic_baire`, `Descriptive.isCompact_Iic_baire`,
  `Descriptive.exists_le_of_isCompact_baire`,
  `Descriptive.isFinite_eval_image_of_compacts_baire`: closedness and compactness of pointwise
  initial boxes in Baire space and pointwise boundedness of compact subsets.
- `Descriptive.baireCompactSup`, `Descriptive.baireCompactSup_apply`,
  `Descriptive.baireCompactSup_bot`, `Descriptive.le_baireCompactSup`,
  `Descriptive.monotone_baireCompactSup`, `Descriptive.baireCompactSup_singleton`,
  `Descriptive.baireCompactBox`, `Descriptive.mem_baireCompactBox_iff`,
  `Descriptive.coe_baireCompactBox`, `Descriptive.monotone_baireCompactBox`,
  `Descriptive.le_baireCompactBox_baireCompactSup`,
  `Descriptive.baireCompactSup_baireCompactBox`, `Descriptive.baireCompactSup_le_iff`,
  `Descriptive.gc_baireCompactSup_baireCompactBox`,
  `Descriptive.giBaireCompactSupBaireCompactBox`: coordinatewise supremum and compact bounding box
  operators and their Galois insertion between `TopologicalSpace.Compacts (ℕ → ℕ)` and `ℕ → ℕ`.
- `Descriptive.not_baireSpace_of_countable_accPt`,
  `Descriptive.not_baireSpace_of_countable_accPt_univ`, `not_baireSpace_rat` (re-exported from
  `PaperLib.Topology.Baire.BanachCategory`),
  `Descriptive.exists_mem_not_mem_of_isOpen_isCompact_rat`,
  `Descriptive.isCompact_interior_eq_empty_rat`: every nonempty countable $T_1$ space without
  isolated points fails to be Baire, $\mathbb{Q}$ is not a Baire space, and every compact subset of
  $\mathbb{Q}$ has empty interior in $\mathbb{Q}$.
-/

@[expose] public section

namespace Descriptive

section BaireCompactBoxes

open TopologicalSpace

/-- The pointwise dominance graph
$\{(b, g) \in (\mathbb{N} \to \mathbb{N}) \times (\mathbb{N} \to \mathbb{N}) \mid g \le b\}$
in Baire space $\mathbb{N} \to \mathbb{N}$. -/
def baireCompactGraph : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
  {p | p.2 ≤ p.1}

/-- Definitional equality unfolding `baireCompactGraph`. -/
lemma baireCompactGraph_def :
    baireCompactGraph = {p : (ℕ → ℕ) × (ℕ → ℕ) | p.2 ≤ p.1} := rfl

/-- A pair $(b, g)$ of sequences in $\mathbb{N} \to \mathbb{N}$ belongs to the pointwise dominance
graph if and only if $g \le b$ pointwise. -/
@[simp, grind =] lemma mem_baireCompactGraph_iff {p : (ℕ → ℕ) × (ℕ → ℕ)} :
    p ∈ baireCompactGraph ↔ p.2 ≤ p.1 := Iff.rfl

/-- The pointwise dominance graph is closed in
$(\mathbb{N} \to \mathbb{N}) \times (\mathbb{N} \to \mathbb{N})$. -/
lemma isClosed_baireCompactGraph : IsClosed baireCompactGraph := by
  have h_eq : baireCompactGraph =
      ⋂ n : ℕ, (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦ (p.1 n, p.2 n)) ⁻¹'
        {q : ℕ × ℕ | q.2 ≤ q.1} := by
    ext ⟨b, g⟩
    simp [baireCompactGraph, Pi.le_def]
  rw [h_eq]
  refine isClosed_iInter fun n ↦ (isClosed_discrete _).preimage ?_
  exact ((continuous_apply n).comp continuous_fst).prodMk
    ((continuous_apply n).comp continuous_snd)

/-- For any function $b : \mathbb{N} \to \mathbb{N}$, the pointwise initial segment
$\{g : \mathbb{N} \to \mathbb{N} \mid g \le b\}$ is closed in the product topology on
$\mathbb{N} \to \mathbb{N}$. -/
lemma isClosed_Iic_baire (b : ℕ → ℕ) : IsClosed {g : ℕ → ℕ | g ≤ b} :=
  isClosed_baireCompactGraph.preimage (continuous_const.prodMk continuous_id)

/-- For any function $b : \mathbb{N} \to \mathbb{N}$, the pointwise initial segment
$\{g : \mathbb{N} \to \mathbb{N} \mid g \le b\}$ is compact in the product topology on
$\mathbb{N} \to \mathbb{N}$ by Tychonoff's theorem. -/
theorem isCompact_Iic_baire (b : ℕ → ℕ) :
    IsCompact {g : ℕ → ℕ | g ≤ b} := by
  have heq : {g : ℕ → ℕ | g ≤ b} = Set.pi Set.univ (fun n ↦ {m : ℕ | m ≤ b n}) := by
    ext g
    simp [Pi.le_def]
  rw [heq]
  exact isCompact_univ_pi fun n ↦ (Set.finite_le_nat (b n)).isCompact

/-- Every compact subset of Baire space $\mathbb{N} \to \mathbb{N}$ is bounded above in the
pointwise order. -/
theorem exists_le_of_isCompact_baire {K : Set (ℕ → ℕ)} (hK : IsCompact K) :
    ∃ b : ℕ → ℕ, ∀ f ∈ K, f ≤ b := by
  have hfin : ∀ n : ℕ, ((fun f : ℕ → ℕ ↦ f n) '' K).Finite := fun n ↦
    (hK.image (continuous_apply n)).finite_of_discrete
  refine ⟨fun n ↦ (hfin n).toFinset.sup id, fun f hf n ↦ ?_⟩
  exact Finset.le_sup (f := id) ((hfin n).mem_toFinset.mpr ⟨f, hf, rfl⟩)

/-- For a compact subset $K \in \mathcal{K}(\mathbb{N} \to \mathbb{N})$ of Baire space and a
coordinate $n \in \mathbb{N}$, the $n$-th coordinate projection $\{x(n) \mid x \in K\}$ is
finite. -/
lemma isFinite_eval_image_of_compacts_baire (K : Compacts (ℕ → ℕ)) (n : ℕ) :
    ((fun x : ℕ → ℕ ↦ x n) '' (K : Set (ℕ → ℕ))).Finite :=
  (K.isCompact.image (continuous_apply n)).finite_of_discrete

/-- For $K \in \mathcal{K}(\mathbb{N} \to \mathbb{N})$, the coordinatewise supremum bounding
sequence $s_K : \mathbb{N} \to \mathbb{N}$ defined by $s_K(n) = \sup_{x \in K} x(n)$ (with the
lattice convention $s_\emptyset = 0$). -/
noncomputable def baireCompactSup (K : Compacts (ℕ → ℕ)) (n : ℕ) : ℕ :=
  (isFinite_eval_image_of_compacts_baire K n).toFinset.sup id

/-- Definitional equality unfolding `baireCompactSup`. -/
lemma baireCompactSup_def (K : Compacts (ℕ → ℕ)) :
    baireCompactSup K =
      fun n ↦ (isFinite_eval_image_of_compacts_baire K n).toFinset.sup id := rfl

/-- Evaluation of `baireCompactSup K` at coordinate `n` as the supremum of the finite coordinate
image `{x n | x ∈ K}`. -/
@[simp, grind =] lemma baireCompactSup_apply (K : Compacts (ℕ → ℕ)) (n : ℕ) :
    baireCompactSup K n =
      (isFinite_eval_image_of_compacts_baire K n).toFinset.sup id := rfl

/-- On the empty compact subset `⊥`, the coordinatewise supremum sequence is `0`. -/
@[simp, grind =] lemma baireCompactSup_bot : baireCompactSup ⊥ = 0 := by
  ext n
  simp [baireCompactSup_apply]

/-- Every element $x \in K$ of $K \in \mathcal{K}(\mathbb{N} \to \mathbb{N})$ is coordinatewise
bounded by the coordinatewise supremum $s_K$. -/
lemma le_baireCompactSup {K : Compacts (ℕ → ℕ)} {x : ℕ → ℕ} (hx : x ∈ K) :
    x ≤ baireCompactSup K := fun n ↦ by
  rw [baireCompactSup_apply]
  exact Finset.le_sup (f := id)
    ((isFinite_eval_image_of_compacts_baire K n).mem_toFinset.mpr
      (Set.mem_image_of_mem (fun y : ℕ → ℕ ↦ y n) hx))

/-- The coordinatewise supremum map $K \mapsto s_K$ from $\mathcal{K}(\mathbb{N} \to \mathbb{N})$
to $\mathbb{N} \to \mathbb{N}$ is monotone. -/
lemma monotone_baireCompactSup : Monotone baireCompactSup := by
  intro K L hKL n
  rw [baireCompactSup_apply, baireCompactSup_apply]
  refine Finset.sup_mono fun m hm ↦ ?_
  rw [Set.Finite.mem_toFinset] at hm ⊢
  exact Set.image_mono hKL hm

/-- On a singleton $\{g\} \in \mathcal{K}(\mathbb{N} \to \mathbb{N})$, the coordinatewise supremum
equals $g$. -/
@[simp, grind =] lemma baireCompactSup_singleton (g : ℕ → ℕ) :
    baireCompactSup {g} = g := by
  ext n
  refine le_antisymm ?_ (le_baireCompactSup ((Compacts.mem_singleton g g).mpr rfl) n)
  rw [baireCompactSup_apply]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [Set.Finite.mem_toFinset, Compacts.coe_singleton, Set.image_singleton,
    Set.mem_singleton_iff] at hm
  subst hm
  exact le_rfl

/-- For $f : \mathbb{N} \to \mathbb{N}$, the compact bounding box
$B(f) = \{x : \mathbb{N} \to \mathbb{N} \mid x \le f\} \in \mathcal{K}(\mathbb{N} \to \mathbb{N})$.
-/
def baireCompactBox (f : ℕ → ℕ) : Compacts (ℕ → ℕ) :=
  ⟨{x : ℕ → ℕ | x ≤ f}, isCompact_Iic_baire f⟩

/-- Definitional equality unfolding `baireCompactBox`. -/
lemma baireCompactBox_def (f : ℕ → ℕ) :
    baireCompactBox f = ⟨{x : ℕ → ℕ | x ≤ f}, isCompact_Iic_baire f⟩ := rfl

/-- A sequence $x : \mathbb{N} \to \mathbb{N}$ belongs to the compact bounding box $B(f)$ if and
only if $x \le f$ pointwise. -/
@[simp, grind =] lemma mem_baireCompactBox_iff {f : ℕ → ℕ} {x : ℕ → ℕ} :
    x ∈ baireCompactBox f ↔ x ≤ f := Iff.rfl

/-- Coercion of `baireCompactBox f` to `Set (ℕ → ℕ)` is `{x : ℕ → ℕ | x ≤ f}`. -/
@[simp, grind =] lemma coe_baireCompactBox (f : ℕ → ℕ) :
    (baireCompactBox f : Set (ℕ → ℕ)) = {x : ℕ → ℕ | x ≤ f} := rfl

/-- The compact bounding box map $f \mapsto B(f)$ from $\mathbb{N} \to \mathbb{N}$ to
$\mathcal{K}(\mathbb{N} \to \mathbb{N})$ is monotone. -/
lemma monotone_baireCompactBox : Monotone baireCompactBox :=
  fun _ _ hfg _ hx n ↦ le_trans (hx n) (hfg n)

/-- Every compact subset $K \in \mathcal{K}(\mathbb{N} \to \mathbb{N})$ is contained in the compact
bounding box of its coordinatewise supremum. -/
lemma le_baireCompactBox_baireCompactSup (K : Compacts (ℕ → ℕ)) :
    K ≤ baireCompactBox (baireCompactSup K) :=
  fun _ hx ↦ le_baireCompactSup hx

/-- The coordinatewise supremum of the compact bounding box $B(f)$ equals $f$. -/
@[simp, grind =] lemma baireCompactSup_baireCompactBox (f : ℕ → ℕ) :
    baireCompactSup (baireCompactBox f) = f := by
  ext n
  refine le_antisymm ?_
    (le_baireCompactSup (K := baireCompactBox f) (x := f) (fun _ ↦ le_rfl) n)
  rw [baireCompactSup_apply]
  refine Finset.sup_le fun m hm ↦ ?_
  rw [Set.Finite.mem_toFinset] at hm
  rcases hm with ⟨g, hg, rfl⟩
  exact hg n

/-- For every compact subset $K \in \mathcal{K}(\mathbb{N} \to \mathbb{N})$ and sequence
$f : \mathbb{N} \to \mathbb{N}$, $s_K \le f$ holds if and only if $K \subseteq B(f)$. -/
lemma baireCompactSup_le_iff {K : Compacts (ℕ → ℕ)} {f : ℕ → ℕ} :
    baireCompactSup K ≤ f ↔ K ≤ baireCompactBox f := by
  constructor
  · intro h x hx n
    exact le_trans (le_baireCompactSup hx n) (h n)
  · intro h n
    rw [baireCompactSup_apply]
    refine Finset.sup_le fun m hm ↦ ?_
    rw [Set.Finite.mem_toFinset] at hm
    rcases hm with ⟨g, hg, rfl⟩
    exact h hg n

/-- The coordinatewise supremum map and the compact bounding box map form a Galois connection
between $\mathcal{K}(\mathbb{N} \to \mathbb{N})$ and $\mathbb{N} \to \mathbb{N}$. -/
lemma gc_baireCompactSup_baireCompactBox :
    GaloisConnection baireCompactSup baireCompactBox :=
  fun _ _ ↦ baireCompactSup_le_iff

/-- The coordinatewise supremum map and the compact bounding box map form a Galois insertion
between $\mathcal{K}(\mathbb{N} \to \mathbb{N})$ and $\mathbb{N} \to \mathbb{N}$. -/
noncomputable def giBaireCompactSupBaireCompactBox :
    GaloisInsertion baireCompactSup baireCompactBox :=
  GaloisInsertion.monotoneIntro monotone_baireCompactBox monotone_baireCompactSup
    le_baireCompactBox_baireCompactSup baireCompactSup_baireCompactBox

/-- Definitional equality unfolding `giBaireCompactSupBaireCompactBox`. -/
lemma giBaireCompactSupBaireCompactBox_def :
    giBaireCompactSupBaireCompactBox =
      GaloisInsertion.monotoneIntro monotone_baireCompactBox monotone_baireCompactSup
        le_baireCompactBox_baireCompactSup baireCompactSup_baireCompactBox := rfl

/-- In Baire space $\mathbb{N} \to \mathbb{N}$, the sequence $n \mapsto n$ belongs to the compact
bounding box of $n \mapsto n + 1$. -/
lemma id_mem_baireCompactBox_succ :
    (fun n : ℕ ↦ n) ∈ baireCompactBox (fun n : ℕ ↦ n + 1) :=
  fun n ↦ Nat.le_succ n

/-- In Baire space $\mathbb{N} \to \mathbb{N}$, the sequence $n \mapsto n + 2$ does not belong to
the compact bounding box of $n \mapsto n + 1$. -/
lemma add_two_not_mem_baireCompactBox_succ :
    (fun n : ℕ ↦ n + 2) ∉ baireCompactBox (fun n : ℕ ↦ n + 1) := by
  intro h
  have h0 : 2 ≤ 1 := h 0
  omega

/-- The pointwise dominance graph in
$(\mathbb{N} \to \mathbb{N}) \times (\mathbb{N} \to \mathbb{N})$ contains a pair of distinct
sequences $(n \mapsto n + 1, n \mapsto n)$. -/
lemma exists_mem_baireCompactGraph_ne :
    ∃ p ∈ baireCompactGraph, p.1 ≠ p.2 := by
  refine ⟨(fun n : ℕ ↦ n + 1, fun n : ℕ ↦ n), fun n ↦ Nat.le_succ n, ?_⟩
  intro h
  have h0 : 1 = 0 := congrFun h 0
  omega

/-- The pointwise dominance graph in
$(\mathbb{N} \to \mathbb{N}) \times (\mathbb{N} \to \mathbb{N})$ is nonempty. -/
lemma baireCompactGraph_nonempty : baireCompactGraph.Nonempty := by
  rcases exists_mem_baireCompactGraph_ne with ⟨p, hp, -⟩
  exact ⟨p, hp⟩

/-- The pointwise dominance graph in
$(\mathbb{N} \to \mathbb{N}) \times (\mathbb{N} \to \mathbb{N})$ is a proper subset of the product
space. -/
lemma baireCompactGraph_ne_univ : baireCompactGraph ≠ Set.univ := by
  intro h
  have hmem : ((fun n : ℕ ↦ n), (fun n : ℕ ↦ n + 1)) ∈ baireCompactGraph :=
    h ▸ Set.mem_univ _
  have h0 : 1 ≤ 0 := hmem 0
  omega

end BaireCompactBoxes

section CompactSubsetsOfRat

open Set Filter Topology

/-- Any nonempty countable $T_1$ space without isolated points is not a Baire space. -/
lemma not_baireSpace_of_countable_accPt {X : Type*} [TopologicalSpace X] [Countable X] [Nonempty X]
    [T1Space X] (hacc : ∀ x : X, (𝓝[≠] x).NeBot) : ¬ BaireSpace X := by
  intro hB
  rcases exists_surjective_nat X with ⟨g, hg⟩
  have ho : ∀ n : ℕ, IsOpen ({g n}ᶜ : Set X) := fun _ ↦ isClosed_singleton.isOpen_compl
  have hd : ∀ n : ℕ, Dense ({g n}ᶜ : Set X) := fun n ↦ by
    have : (𝓝[{g n}ᶜ] (g n)).NeBot := hacc (g n)
    exact dense_compl_singleton (g n)
  have hd_inter : Dense (⋂ n : ℕ, ({g n}ᶜ : Set X)) := dense_iInter_of_isOpen_nat ho hd
  have hempty : (⋂ n : ℕ, ({g n}ᶜ : Set X)) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false]
    intro h
    rcases hg x with ⟨n, rfl⟩
    exact h n rfl
  rw [hempty] at hd_inter
  rcases ‹Nonempty X› with ⟨x₀⟩
  have hmem : x₀ ∈ closure (∅ : Set X) := by
    rw [hd_inter.closure_eq]
    exact Set.mem_univ x₀
  rw [closure_empty] at hmem
  exact hmem

/-- Any nonempty countable $T_1$ space in which every point is an accumulation point of the whole
space is not a Baire space. -/
lemma not_baireSpace_of_countable_accPt_univ {X : Type*} [TopologicalSpace X] [Countable X]
    [Nonempty X] [T1Space X] (hacc : ∀ x : X, AccPt x (𝓟 Set.univ)) : ¬ BaireSpace X := by
  refine not_baireSpace_of_countable_accPt fun x ↦ ?_
  have hx := hacc x
  rwa [AccPt, principal_univ, inf_top_eq] at hx

/-- Every compact subset of $\mathbb{Q}$ has empty interior in $\mathbb{Q}$: for every nonempty open
set $V \subseteq \mathbb{Q}$ and every compact set $K \subseteq \mathbb{Q}$, there exists $q \in V$
with $q \notin K$. -/
theorem exists_mem_not_mem_of_isOpen_isCompact_rat {V K : Set ℚ} (hV : IsOpen V)
    (hne : V.Nonempty) (hK : IsCompact K) : ∃ q ∈ V, q ∉ K := by
  by_contra! hsub
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV q₀ hq₀
  obtain ⟨r, hr0, hrδ⟩ := exists_rat_btwn (half_pos hδ)
  let B : Set ℚ := Metric.closedBall q₀ r
  have hB_sub : B ⊆ K :=
    Subset.trans (Metric.closedBall_subset_ball (by linarith)) (Subset.trans hball hsub)
  have hB_comp : IsCompact B := hK.of_isClosed_subset Metric.isClosed_closedBall hB_sub
  have : CompleteSpace B := hB_comp.isComplete.completeSpace_coe
  have hBaire : BaireSpace B := inferInstance
  have : Nonempty B := ⟨⟨q₀, Metric.mem_closedBall_self (le_of_lt hr0)⟩⟩
  have hacc : ∀ x : B, (𝓝[≠] x).NeBot := fun x ↦ by
    rw [Metric.nhdsWithin_basis_ball.neBot_iff]
    intro ε hε
    obtain ⟨d, hd0, hd_lt⟩ := exists_rat_btwn (lt_min hε hr0)
    have hd_pos : (0 : ℚ) < d := by exact_mod_cast hd0
    have hd_ε : (d : ℝ) < ε := lt_of_lt_of_le hd_lt (min_le_left _ _)
    have hd_r : (d : ℝ) < r := lt_of_lt_of_le hd_lt (min_le_right _ _)
    have hxB : |(x.val : ℝ) - (q₀ : ℝ)| ≤ r := by
      simpa [Rat.dist_eq] using Metric.mem_closedBall.mp x.property
    rcases le_or_gt x.val q₀ with hle | hgt
    · have hle' : (x.val : ℝ) ≤ q₀ := by exact_mod_cast hle
      have hyB : x.val + d ∈ B := by
        rw [Metric.mem_closedBall, Rat.dist_eq]; push_cast
        rw [abs_le] at hxB ⊢; constructor <;> linarith
      refine ⟨⟨x.val + d, hyB⟩, ?_, ?_⟩
      · rw [Metric.mem_ball, Subtype.dist_eq, Rat.dist_eq]; push_cast
        rwa [add_sub_cancel_left, abs_of_pos hd0]
      · simp only [mem_compl_iff, mem_singleton_iff, Subtype.ext_iff]; linarith
    · have hgt' : (q₀ : ℝ) < x.val := by exact_mod_cast hgt
      have hyB : x.val - d ∈ B := by
        rw [Metric.mem_closedBall, Rat.dist_eq]; push_cast
        rw [abs_le] at hxB ⊢; constructor <;> linarith
      refine ⟨⟨x.val - d, hyB⟩, ?_, ?_⟩
      · rw [Metric.mem_ball, Subtype.dist_eq, Rat.dist_eq]; push_cast
        rwa [sub_sub_cancel_left, abs_neg, abs_of_pos hd0]
      · simp only [mem_compl_iff, mem_singleton_iff, Subtype.ext_iff]; linarith
  exact not_baireSpace_of_countable_accPt hacc hBaire

/-- Every compact subset $K \subseteq \mathbb{Q}$ has empty interior in $\mathbb{Q}$. -/
theorem isCompact_interior_eq_empty_rat {K : Set ℚ} (hK : IsCompact K) : interior K = ∅ := by
  by_contra hne
  obtain ⟨q, hq_int, hq_not_K⟩ :=
    exists_mem_not_mem_of_isOpen_isCompact_rat isOpen_interior
      (Set.ne_empty_iff_nonempty.mp hne) hK
  exact hq_not_K (interior_subset hq_int)

end CompactSubsetsOfRat

end Descriptive
