module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card

/-!
# Sample Compression Schemes and Finite Partial Concepts

This module develops sample compression schemes for binary concept classes $\mathcal{C} \subseteq
\mathrm{Bool}^X$ in the extended reconstruction-family framework of Floyd and Warmuth (1995) and
Johnson and Laskowski (2010), formalized independently of any particular upper bound construction:

1. **Finite partial concepts and restriction classes**: `ProbabilityTheory.FinPartialConcept`,
   `ProbabilityTheory.finRestrictions`, and `ProbabilityTheory.restrictConcept`.
2. **Extended $d$-compression schemes**: `ProbabilityTheory.CompressionScheme`,
   `ProbabilityTheory.HasCompression`, and `ProbabilityTheory.HasBoundedCompression`, together with
   monotonicity in concept-class inclusion, reconstruction budget, and compression size.
3. **Zero-compression cardinality bound and `Bool` witnesses**:
   `ProbabilityTheory.ncard_le_reconstruct_card_of_compressionScheme_zero` and nontrivial positive
   and negative witnesses on `Bool`.

## Main declarations

- `ProbabilityTheory.FinPartialConcept`, `ProbabilityTheory.FinPartialConcept.eq_of_dom_eq`
- `ProbabilityTheory.finRestrictions`, `ProbabilityTheory.finRestrictions_def`,
  `ProbabilityTheory.mem_finRestrictions_iff`, `ProbabilityTheory.finRestrictions_mono`,
  `ProbabilityTheory.finRestrictions_empty`
- `ProbabilityTheory.restrictConcept`, `ProbabilityTheory.restrictConcept_dom`,
  `ProbabilityTheory.restrictConcept_toFun`,
  `ProbabilityTheory.restrictConcept_mem_finRestrictions`
- `ProbabilityTheory.CompressionScheme`, `ProbabilityTheory.HasCompression`,
  `ProbabilityTheory.hasCompression_def`, `ProbabilityTheory.hasCompression_iff`,
  `ProbabilityTheory.HasCompression.mono_class`, `ProbabilityTheory.HasCompression.mono_dim`
- `ProbabilityTheory.HasBoundedCompression`, `ProbabilityTheory.hasBoundedCompression_def`,
  `ProbabilityTheory.hasBoundedCompression_iff`,
  `ProbabilityTheory.HasBoundedCompression.hasCompression`,
  `ProbabilityTheory.HasBoundedCompression.mono_class`,
  `ProbabilityTheory.HasBoundedCompression.mono_bound`,
  `ProbabilityTheory.HasBoundedCompression.mono_dim`,
  `ProbabilityTheory.hasBoundedCompression_empty`,
  `ProbabilityTheory.hasBoundedCompression_singleton`
- `ProbabilityTheory.ncard_le_reconstruct_card_of_compressionScheme_zero`,
  `ProbabilityTheory.exists_nontrivial_hasBoundedCompression_zero`,
  `ProbabilityTheory.exists_nontrivial_not_hasBoundedCompression_zero`,
  `ProbabilityTheory.exists_nontrivial_hasBoundedCompression_one`

## References

* Hunter Chase, James Freitag, Lev Reyzin, *Applications of Littlestone dimension to query
  learning and to compression*, MFCS 2024, Definition 4.1, p. 42:7,
  DOI: 10.4230/LIPIcs.MFCS.2024.42; arXiv:2310.04812 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

/-! ### Finite Partial Concepts and Restriction Classes -/

/-- A finite partial binary concept over an instance domain $X$, consisting of a finite subset
`dom : Finset X` and a Boolean labeling `toFun : dom → Bool`. -/
@[ext]
structure FinPartialConcept (X : Type*) where
  /-- The finite subset $F = \mathrm{dom}(f) \subseteq X$ on which the partial concept is
  defined. -/
  dom : Finset X
  /-- The Boolean labeling $f : \mathrm{dom}(f) \to \mathrm{Bool}$. -/
  toFun : dom → Bool

/-- Two finite partial concepts with equal domains are equal if they agree pointwise on their
common domain. -/
lemma FinPartialConcept.eq_of_dom_eq {X : Type*} {f₁ f₂ : FinPartialConcept X}
    (hdom : f₁.dom = f₂.dom)
    (hval : ∀ x : X, (hx : x ∈ f₁.dom) →
      f₁.toFun ⟨x, hx⟩ = f₂.toFun ⟨x, hdom ▸ hx⟩) : f₁ = f₂ := by
  rcases f₁ with ⟨d₁, g₁⟩
  rcases f₂ with ⟨d₂, g₂⟩
  dsimp at hdom hval
  subst hdom
  congr
  funext ⟨x, hx⟩
  exact hval x hx

/-- The set $\mathcal{C}_{\mathrm{fin}}$ of finite restrictions $g|_F$ of concepts
$g \in \mathcal{C}$ to finite subsets $F \subseteq X$. -/
def finRestrictions {X : Type*} (C : Set (X → Bool)) : Set (FinPartialConcept X) :=
  {f : FinPartialConcept X | ∃ g ∈ C, ∀ x : f.dom, g x.val = f.toFun x}

/-- Unfolding formula for `ProbabilityTheory.finRestrictions`. -/
lemma finRestrictions_def {X : Type*} (C : Set (X → Bool)) :
    finRestrictions C =
      {f : FinPartialConcept X | ∃ g ∈ C, ∀ x : f.dom, g x.val = f.toFun x} := by
  unfold finRestrictions; rfl

/-- Membership characterization for `ProbabilityTheory.finRestrictions`. -/
lemma mem_finRestrictions_iff {X : Type*} {C : Set (X → Bool)} {f : FinPartialConcept X} :
    f ∈ finRestrictions C ↔ ∃ g ∈ C, ∀ x : f.dom, g x.val = f.toFun x := by
  rw [finRestrictions_def]; rfl

/-- `ProbabilityTheory.finRestrictions` is monotone with respect to concept-class inclusion. -/
lemma finRestrictions_mono {X : Type*} {C₁ C₂ : Set (X → Bool)} (hsub : C₁ ⊆ C₂) :
    finRestrictions C₁ ⊆ finRestrictions C₂ :=
  fun _ ⟨g, hg, hgf⟩ ↦ ⟨g, hsub hg, hgf⟩

/-- The finite restriction class of the empty concept class is empty. -/
@[simp]
lemma finRestrictions_empty {X : Type*} :
    finRestrictions (∅ : Set (X → Bool)) = ∅ := by
  ext f
  simp [mem_finRestrictions_iff]

/-- The finite partial concept obtained by restricting a total concept $g : X \to \mathrm{Bool}$ to
a finite subset $F \subseteq X$. -/
def restrictConcept {X : Type*} (g : X → Bool) (F : Finset X) : FinPartialConcept X where
  dom := F
  toFun x := g x.val

/-- The domain of `ProbabilityTheory.restrictConcept g F` is `F`. -/
@[simp]
lemma restrictConcept_dom {X : Type*} (g : X → Bool) (F : Finset X) :
    (restrictConcept g F).dom = F := by
  unfold restrictConcept; rfl

/-- Evaluating `ProbabilityTheory.restrictConcept g F` at `x` returns `g x.1`. -/
@[simp]
lemma restrictConcept_toFun {X : Type*} (g : X → Bool) (F : Finset X)
    (x : (restrictConcept g F).dom) :
    (restrictConcept g F).toFun x = g x.val := by
  unfold restrictConcept; rfl

/-- Restricting any concept $g \in \mathcal{C}$ to a finite subset $F \subseteq X$ produces an
element of `ProbabilityTheory.finRestrictions C`. -/
lemma restrictConcept_mem_finRestrictions {X : Type*} {C : Set (X → Bool)} {g : X → Bool}
    (hg : g ∈ C) (F : Finset X) :
    restrictConcept g F ∈ finRestrictions C :=
  ⟨g, hg, fun x ↦ by simp⟩

/-! ### Extended Sample Compression Schemes -/

/-- A local variant of an extended $d$-compression scheme for a concept class
$\mathcal{C} \subseteq \mathrm{Bool}^X$, with a total compression map $\kappa$ from all finite
partial concepts over $X$ to $X^d$ and a finite family $\mathcal{R}$ of reconstruction functions
$\rho : X^d \to \mathrm{Bool}^X$. Unlike the restricted compression map in Definition 4.1 of
Chase, Freitag and Reyzin (2024), the map is also defined on partial concepts not realized by
$\mathcal{C}$. In particular, if $X$ is empty and $d > 0$, this total map cannot exist even when
$\mathcal{C}$ is empty.
The correctness requirements hold for every $f \in \mathcal{C}_{\mathrm{fin}}$:
(1) all $d$ coordinates of $\kappa(f)$ lie in $\mathrm{dom}(f)$ (when $\mathrm{dom}(f)$ is
nonempty), and
(2) $f = \rho(\kappa(f))|_{\mathrm{dom}(f)}$ for at least one $\rho \in \mathcal{R}$. -/
structure CompressionScheme {X : Type*} (C : Set (X → Bool)) (d : ℕ) where
  /-- The total compression map on finite partial concepts; the correctness requirements
  below concern only realizable restrictions in $\mathcal{C}_{\mathrm{fin}}$. -/
  compress : FinPartialConcept X → (Fin d → X)
  /-- The finite family $\mathcal{R}$ of reconstruction functions
  $\rho : X^d \to \mathrm{Bool}^X$. -/
  reconstruct : Finset ((Fin d → X) → (X → Bool))
  /-- For every $f \in \mathcal{C}_{\mathrm{fin}}$ with nonempty domain, every entry of
  $\kappa(f)$ belongs to $\mathrm{dom}(f)$. -/
  compress_mem_dom : ∀ f ∈ finRestrictions C, f.dom.Nonempty →
    ∀ i : Fin d, compress f i ∈ f.dom
  /-- For every $f \in \mathcal{C}_{\mathrm{fin}}$, some reconstruction function
  $\rho \in \mathcal{R}$ satisfies $\rho(\kappa(f))|_{\mathrm{dom}(f)} = f$. -/
  exists_reconstruct_eq : ∀ f ∈ finRestrictions C, ∃ ρ ∈ reconstruct,
    ∀ x : f.dom, ρ (compress f) x.val = f.toFun x

/-- Predicate asserting that $\mathcal{C}$ admits an extended $d$-compression scheme. -/
def HasCompression {X : Type*} (C : Set (X → Bool)) (d : ℕ) : Prop :=
  Nonempty (CompressionScheme C d)

/-- Unfolding formula for `ProbabilityTheory.HasCompression`. -/
lemma hasCompression_def {X : Type*} (C : Set (X → Bool)) (d : ℕ) :
    HasCompression C d = Nonempty (CompressionScheme C d) := by
  unfold HasCompression; rfl

/-- Characterization of `ProbabilityTheory.HasCompression`. -/
lemma hasCompression_iff {X : Type*} {C : Set (X → Bool)} {d : ℕ} :
    HasCompression C d ↔ Nonempty (CompressionScheme C d) := by
  rw [hasCompression_def]

/-- Predicate asserting that $\mathcal{C}$ admits an extended $d$-compression scheme with at most
$k$ reconstruction functions. -/
def HasBoundedCompression {X : Type*} (C : Set (X → Bool)) (d k : ℕ) : Prop :=
  ∃ S : CompressionScheme C d, S.reconstruct.card ≤ k

/-- Unfolding formula for `ProbabilityTheory.HasBoundedCompression`. -/
lemma hasBoundedCompression_def {X : Type*} (C : Set (X → Bool)) (d k : ℕ) :
    HasBoundedCompression C d k = ∃ S : CompressionScheme C d, S.reconstruct.card ≤ k := by
  unfold HasBoundedCompression; rfl

/-- Characterization of `ProbabilityTheory.HasBoundedCompression`. -/
lemma hasBoundedCompression_iff {X : Type*} {C : Set (X → Bool)} {d k : ℕ} :
    HasBoundedCompression C d k ↔ ∃ S : CompressionScheme C d, S.reconstruct.card ≤ k := by
  rw [hasBoundedCompression_def]

/-- Any bounded compression scheme witnesses `ProbabilityTheory.HasCompression`. -/
lemma HasBoundedCompression.hasCompression {X : Type*} {C : Set (X → Bool)} {d k : ℕ}
    (h : HasBoundedCompression C d k) : HasCompression C d :=
  let ⟨S, _⟩ := h
  ⟨S⟩

/-- Every subclass of a $d$-compressible concept class is $d$-compressible. -/
lemma HasCompression.mono_class {X : Type*} {C₁ C₂ : Set (X → Bool)} {d : ℕ}
    (hsub : C₁ ⊆ C₂) (h : HasCompression C₂ d) : HasCompression C₁ d := by
  obtain ⟨S⟩ := h
  exact ⟨⟨S.compress, S.reconstruct,
    fun f hf ↦ S.compress_mem_dom f (finRestrictions_mono hsub hf),
    fun f hf ↦ S.exists_reconstruct_eq f (finRestrictions_mono hsub hf)⟩⟩

/-- Every subclass of a class admitting $(d, k)$-compression admits $(d, k)$-compression. -/
lemma HasBoundedCompression.mono_class {X : Type*} {C₁ C₂ : Set (X → Bool)} {d k : ℕ}
    (hsub : C₁ ⊆ C₂) (h : HasBoundedCompression C₂ d k) : HasBoundedCompression C₁ d k := by
  obtain ⟨S, hcard⟩ := h
  exact ⟨⟨S.compress, S.reconstruct,
    fun f hf ↦ S.compress_mem_dom f (finRestrictions_mono hsub hf),
    fun f hf ↦ S.exists_reconstruct_eq f (finRestrictions_mono hsub hf)⟩, hcard⟩

/-- Relaxing the reconstruction-family size bound preserves `HasBoundedCompression`. -/
lemma HasBoundedCompression.mono_bound {X : Type*} {C : Set (X → Bool)} {d k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : HasBoundedCompression C d k₁) : HasBoundedCompression C d k₂ :=
  let ⟨S, hcard⟩ := h
  ⟨S, hcard.trans hle⟩

private noncomputable def padCompress {X : Type*} [Nonempty X] {d₁ d₂ : ℕ}
    (compress : FinPartialConcept X → (Fin d₁ → X)) (f : FinPartialConcept X) : Fin d₂ → X := by
  classical
  exact if h0 : d₁ = 0 then
    if hd : f.dom.Nonempty then fun _ ↦ Classical.choose hd else fun _ ↦ Classical.arbitrary X
  else
    let i0 : Fin d₁ := ⟨0, Nat.pos_of_ne_zero h0⟩
    fun i ↦ if hi : i.val < d₁ then compress f ⟨i.val, hi⟩ else compress f i0

private def projReconstruct {X : Type*} {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (ρ : (Fin d₁ → X) → (X → Bool)) : (Fin d₂ → X) → (X → Bool) :=
  fun t ↦ ρ (fun i ↦ t ⟨i.val, i.isLt.trans_le hd⟩)

private lemma padCompress_mem_dom {X : Type*} [Nonempty X] {C : Set (X → Bool)} {d₁ d₂ : ℕ}
    (S : CompressionScheme C d₁) {f : FinPartialConcept X} (hf : f ∈ finRestrictions C)
    (hdom : f.dom.Nonempty) (i : Fin d₂) :
    padCompress S.compress f i ∈ f.dom := by
  classical
  unfold padCompress
  by_cases h0 : d₁ = 0
  · simp only [h0, ↓reduceDIte, hdom]
    exact Classical.choose_spec hdom
  · simp only [h0, ↓reduceDIte]
    by_cases hi : i.val < d₁
    · simp only [hi, ↓reduceDIte]
      exact S.compress_mem_dom f hf hdom ⟨i.val, hi⟩
    · simp only [hi, ↓reduceDIte]
      exact S.compress_mem_dom f hf hdom ⟨0, Nat.pos_of_ne_zero h0⟩

private lemma projReconstruct_padCompress {X : Type*} [Nonempty X] {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) (ρ : (Fin d₁ → X) → (X → Bool)) (compress : FinPartialConcept X → (Fin d₁ → X))
    (f : FinPartialConcept X) :
    projReconstruct hd ρ (padCompress compress f) = ρ (compress f) := by
  dsimp only [projReconstruct]
  congr 1
  funext i
  have h0 : d₁ ≠ 0 := Nat.ne_zero_of_lt i.isLt
  have hi : i.val < d₁ := i.isLt
  unfold padCompress
  simp only [h0, ↓reduceDIte, hi]

/-- On a nonempty domain $X$, increasing the compression size $d_1 \le d_2$ preserves
$(d, k)$-compression. -/
lemma HasBoundedCompression.mono_dim {X : Type*} [Nonempty X] {C : Set (X → Bool)}
    {d₁ d₂ k : ℕ} (hle : d₁ ≤ d₂) (h : HasBoundedCompression C d₁ k) :
    HasBoundedCompression C d₂ k := by
  classical
  obtain ⟨S, hcard⟩ := h
  refine ⟨⟨padCompress S.compress, S.reconstruct.image (projReconstruct hle), ?_, ?_⟩,
    Finset.card_image_le.trans hcard⟩
  · intro f hf hdom i
    exact padCompress_mem_dom S hf hdom i
  · intro f hf
    obtain ⟨ρ, hρ_mem, hρ_eq⟩ := S.exists_reconstruct_eq f hf
    refine ⟨projReconstruct hle ρ, Finset.mem_image_of_mem _ hρ_mem, fun x ↦ ?_⟩
    rw [projReconstruct_padCompress]
    exact hρ_eq x

/-- On a nonempty domain $X$, increasing the compression size $d_1 \le d_2$ preserves
`HasCompression`. -/
lemma HasCompression.mono_dim {X : Type*} [Nonempty X] {C : Set (X → Bool)}
    {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂) (h : HasCompression C d₁) :
    HasCompression C d₂ :=
  let ⟨S⟩ := h
  (HasBoundedCompression.mono_dim hle ⟨S, le_rfl⟩).hasCompression

/-- The empty concept class admits a $0$-compression scheme with $0$ reconstruction functions. -/
lemma hasBoundedCompression_empty {X : Type*} :
    HasBoundedCompression (∅ : Set (X → Bool)) 0 0 :=
  ⟨⟨fun _ i ↦ Fin.elim0 i, ∅,
    fun f hf ↦ by simp at hf,
    fun f hf ↦ by simp at hf⟩, by simp⟩

/-- Every singleton concept class $\{g\}$ admits a $0$-compression scheme with $1$ reconstruction
function. -/
lemma hasBoundedCompression_singleton {X : Type*} (g : X → Bool) :
    HasBoundedCompression ({g} : Set (X → Bool)) 0 1 := by
  classical
  refine ⟨⟨fun _ i ↦ Fin.elim0 i, {fun _ ↦ g},
    fun _ _ _ i ↦ Fin.elim0 i, ?_⟩, by simp⟩
  intro f hf
  obtain ⟨h, hh, hfg⟩ := mem_finRestrictions_iff.mp hf
  rw [Set.mem_singleton_iff] at hh
  exact ⟨fun _ ↦ g, Finset.mem_singleton_self _, fun x ↦ by rw [← hfg x, hh]⟩

/-! ### Zero-Compression Lower Bound and Witnesses on `Bool` -/

/-- On a finite domain $X$, every $0$-compression scheme `S` for $\mathcal{C}$ requires at least
$\lvert \mathcal{C} \rvert$ reconstruction functions, since each concept $g \in \mathcal{C}$
restricts to the full finite domain $X$ and must be recovered by some $\rho(\mathrm{elim}_0)$. -/
theorem ncard_le_reconstruct_card_of_compressionScheme_zero {X : Type*} [Finite X]
    {C : Set (X → Bool)} (S : CompressionScheme C 0) :
    C.ncard ≤ S.reconstruct.card := by
  classical
  cases nonempty_fintype X
  let eval0 : ((Fin 0 → X) → (X → Bool)) → (X → Bool) := fun ρ ↦ ρ Fin.elim0
  have hsub : C ⊆ eval0 '' (S.reconstruct : Set ((Fin 0 → X) → (X → Bool))) := by
    intro g hg
    let f := restrictConcept g Finset.univ
    obtain ⟨ρ, hρ_mem, hρ_eq⟩ :=
      S.exists_reconstruct_eq f (restrictConcept_mem_finRestrictions hg Finset.univ)
    refine ⟨ρ, hρ_mem, ?_⟩
    funext x
    have hcomp : S.compress f = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    simpa [eval0, f, hcomp] using hρ_eq ⟨x, Finset.mem_univ x⟩
  exact (Set.ncard_le_ncard hsub (S.reconstruct.finite_toSet.image eval0)).trans
    ((Set.ncard_image_le S.reconstruct.finite_toSet).trans (by simp))

/-- Positive witness for $0$-compression: on `Bool`, the singleton concept class
`{fun _ ↦ false}` admits a $0$-compression scheme with $1$ reconstruction function. -/
theorem exists_nontrivial_hasBoundedCompression_zero :
    ∃ (X : Type) (_ : Nontrivial X) (C : Set (X → Bool)),
      C.Nonempty ∧ HasBoundedCompression C 0 1 :=
  ⟨Bool, inferInstance, {fun _ ↦ false}, Set.singleton_nonempty _,
    hasBoundedCompression_singleton _⟩

/-- Negative witness for $0$-compression: on `Bool`, the full concept class `Set.univ` has
cardinality $4 > 1$ and therefore admits no $0$-compression scheme with $1$ reconstruction
function. -/
theorem exists_nontrivial_not_hasBoundedCompression_zero :
    ∃ (X : Type) (_ : Nontrivial X) (C : Set (X → Bool)),
      C.Nonempty ∧ ¬ HasBoundedCompression C 0 1 := by
  refine ⟨Bool, inferInstance, Set.univ, Set.univ_nonempty, fun ⟨S, hcard⟩ ↦ ?_⟩
  have hle := ncard_le_reconstruct_card_of_compressionScheme_zero S
  have huniv : (Set.univ : Set (Bool → Bool)).ncard = 4 := by
    rw [Set.ncard_univ, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool]
    decide
  omega

/-- Positive witness for $1$-compression: on `Bool`, the $3$-concept class
`{fun _ ↦ false, id, not}` admits an extended $1$-compression scheme with $2$ reconstruction
functions. -/
theorem exists_nontrivial_hasBoundedCompression_one :
    ∃ (X : Type) (_ : Nontrivial X) (C : Set (X → Bool)),
      C.Nonempty ∧ 2 ≤ C.ncard ∧ HasBoundedCompression C 1 2 := by
  classical
  let C : Set (Bool → Bool) := {fun _ ↦ false, id, not}
  let ρ₁ : (Fin 1 → Bool) → (Bool → Bool) := fun t y ↦ decide (y = t 0)
  let ρ₀ : (Fin 1 → Bool) → (Bool → Bool) := fun _ _ ↦ false
  let R : Finset ((Fin 1 → Bool) → (Bool → Bool)) := {ρ₁, ρ₀}
  let κ : FinPartialConcept Bool → (Fin 1 → Bool) := fun f _ ↦
    if h : ∃ x : f.dom, f.toFun x = true then (Classical.choose h).val
    else if hne : f.dom.Nonempty then Classical.choose hne
    else false
  let S : CompressionScheme C 1 := by
    refine ⟨κ, R, ?_, ?_⟩
    · intro f _ hdom _
      dsimp only [κ]
      by_cases h1 : ∃ x : f.dom, f.toFun x = true
      · simp only [h1, ↓reduceDIte]
        exact (Classical.choose h1).property
      · simp only [h1, ↓reduceDIte, hdom]
        exact Classical.choose_spec hdom
    · intro f hf
      obtain ⟨g, hgC, hgf⟩ := mem_finRestrictions_iff.mp hf
      by_cases h1 : ∃ x : f.dom, f.toFun x = true
      · refine ⟨ρ₁, Finset.mem_insert_self _ _, fun y ↦ ?_⟩
        let x₀ := Classical.choose h1
        have hx₀ : f.toFun x₀ = true := Classical.choose_spec h1
        have hgx₀ : g x₀.val = true := (hgf x₀).trans hx₀
        have hκ : κ f 0 = x₀.val := by dsimp only [κ]; simp only [h1, ↓reduceDIte, x₀]
        rcases hgC with rfl | rfl | rfl
        · simp at hgx₀
        · simp only [ρ₁, hκ, ← hgf y, id_eq]
          rw [show x₀.val = true from hgx₀]
          simp
        · simp only [ρ₁, hκ, ← hgf y]
          have hx0_false : x₀.val = false := by cases hx : x₀.val <;> simp_all
          rw [hx0_false]
          cases y.val <;> rfl
      · push Not at h1
        refine ⟨ρ₀, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun y ↦ ?_⟩
        have hyf : f.toFun y = false := Bool.eq_false_iff.mpr (h1 y)
        simp [ρ₀, hyf]
  have hcard : C.ncard = 3 := by
    have hnot1 : (fun _ : Bool ↦ false) ∉ ({id, not} : Set (Bool → Bool)) := by
      rintro (h | h) <;> [have := congrFun h true; have := congrFun h false] <;> simp at this
    have hnot2 : (id : Bool → Bool) ∉ ({not} : Set (Bool → Bool)) := by
      intro h; have := congrFun h true; simp at this
    rw [Set.ncard_insert_of_notMem hnot1 (by simp), Set.ncard_insert_of_notMem hnot2 (by simp),
      Set.ncard_singleton]
  exact ⟨Bool, inferInstance, C, ⟨fun _ ↦ false, Or.inl rfl⟩, by omega,
    ⟨S, Finset.card_le_two⟩⟩

end ProbabilityTheory
