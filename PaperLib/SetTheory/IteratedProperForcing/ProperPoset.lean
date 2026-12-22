module

public import PaperLib.SetTheory.Forcing.CohenCollapse
public import PaperLib.SetTheory.IteratedProperForcing.CompleteEmbedding
public import PaperLib.SetTheory.IteratedProperForcing.CountableClub

/-!
# Proper Forcing Posets, Shelah's Game, and Stationary Preservation

Shelah's theory of proper forcing preorders `(P, ≤)` (`q ≤ p` means `q` extends `p`): master
conditions, `Forcing.IsProper`, Shelah's properness game, Boolean clubs, properness of `ccc` and
`ω`-closed posets, Shelah's three-way `List.TFAE` equivalence, complete/dense embedding invariance,
countable ground covering, `ℵ₁`-preservation, and non-properness of `LevyCollapse`.

## Main declarations
- `Forcing.IsPredenseBelow`, `Forcing.isPredenseBelow_iff_toRegularOpen_le_biSup`,
  `Forcing.IsMasterFor`, `Forcing.IsMasterCondition`, `Forcing.IsProper`, `Forcing.DenseOpenSet`,
  `Forcing.ProperStrategy`, `Forcing.ProperStrategy.IsWinningFrom`,
  `Forcing.HasWinningProperStrategy`, `Forcing.bvCheckSet`, `Forcing.bvSub`, `Forcing.bvSetEq`,
  `Forcing.bvOmegaUnion`, `Forcing.IsBooleanCountable`, `Forcing.IsBooleanClub`,
  `Forcing.HasCCC.isProper`, `Forcing.instIsProperOfHasCCC`, `Forcing.IsOmegaClosed.isProper`,
  `Forcing.instIsProperOfIsOmegaClosed`, `Forcing.isProper_tfae`,
  `Forcing.isProper_iff_forall_hasWinningProperStrategy`,
  `Forcing.isProper_iff_preserves_stationary`, `Forcing.IsProper.exists_club_master_univ`,
  `Forcing.IsProper.preserves_stationary_univ`, `Forcing.IsCompleteEmbedding.isProper`,
  `Forcing.IsDenseEmbedding.isProper_iff`, `Forcing.isProper_nonzeroRegularOpen_iff`,
  `Forcing.isProper_separativeQuotient_iff`, `Forcing.IsProper.exists_countableSubset_covering`,
  `Forcing.IsProper.exists_not_rel_of_not_countable_univ`,
  `Forcing.IsProper.exists_not_rel_of_uncountable`, `Forcing.not_isProper_levyCollapse`,
  `Forcing.nontrivial_isProper_binaryTreeCond`,
  `Forcing.nontrivial_isProper_addPoset_aleph_one_set_nat`, and
  `Forcing.nontrivial_not_isProper_levyCollapse_set_nat`.
-/
@[expose] public section
open scoped Cardinal
universe u v w
namespace Forcing
/-! ### Predensity below a condition, master conditions, properness, and Shelah's game -/
section MasterAndGame
variable {P : Type*} [Preorder P]
/-- A subset `S ⊆ P` is **predense below** `q : P` if every `r ≤ q` is compatible with `S`. -/
def IsPredenseBelow (q : P) (S : Set P) : Prop := ∀ r ≤ q, ∃ s ∈ S, Compat r s

theorem isPredenseBelow_def (q : P) (S : Set P) :
    IsPredenseBelow q S = ∀ r ≤ q, ∃ s ∈ S, Compat r s := rfl

@[simp, grind =] theorem isPredenseBelow_iff {q : P} {S : Set P} :
    IsPredenseBelow q S ↔ ∀ r ≤ q, ∃ s ∈ S, Compat r s := Iff.rfl

/-- Every globally predense subset `S ⊆ P` is predense below every condition `q : P`. -/
theorem IsPredense.isPredenseBelow {S : Set P} (hS : IsPredense S) (q : P) :
    IsPredenseBelow q S := fun r _ ↦ isPredense_iff.mp hS r

/-- Every subset `D ⊆ P` that is dense below `q : P` is predense below `q`. -/
theorem IsDenseBelow.isPredenseBelow {q : P} {D : Set P} (hD : IsDenseBelow q D) :
    IsPredenseBelow q D :=
  fun r hrq ↦ let ⟨s, hsr, hsD⟩ := isDenseBelow_iff.mp hD r hrq; ⟨s, hsD, compat_of_le_left hsr⟩

/-- Predensity below `q` restricts to any stronger condition `q' ≤ q`. -/
theorem IsPredenseBelow.mono_cond {q q' : P} {S : Set P} (hle : q' ≤ q)
    (hS : IsPredenseBelow q S) : IsPredenseBelow q' S := fun r hrq' ↦ hS r (hrq'.trans hle)

/-- Predensity below `q` is upward closed under subset inclusion `S ⊆ T`. -/
theorem IsPredenseBelow.mono {q : P} {S T : Set P} (hS : IsPredenseBelow q S) (hST : S ⊆ T) :
    IsPredenseBelow q T := fun r hrq ↦ let ⟨s, hs, hrs⟩ := hS r hrq; ⟨s, hST hs, hrs⟩

/-- Regular-open criterion: `IsPredenseBelow q S ↔ toRegularOpen q ≤ ⨆ s ∈ S, toRegularOpen s`. -/
theorem isPredenseBelow_iff_toRegularOpen_le_biSup {q : P} {S : Set P} :
    IsPredenseBelow q S ↔ toRegularOpen q ≤ ⨆ s ∈ S, toRegularOpen s := by
  let v : RegularOpenAlgebra P := ⨆ s ∈ S, toRegularOpen s
  change IsPredenseBelow q S ↔ toRegularOpen q ≤ v
  rw [toRegularOpen_le_iff_mem]
  refine ⟨fun h ↦ LowerSet.isRegular_iff.mp v.prop q (isDenseBelow_iff.mpr fun r hrq ↦ ?_),
    fun hq r hrq ↦ ?_⟩
  · obtain ⟨s, hsS, hcompat⟩ := h r hrq
    obtain ⟨w, hwr, hws⟩ := Forcing.compat_iff.mp hcompat
    exact ⟨w, hwr, toRegularOpen_le_iff_mem.mp
      ((toRegularOpen.monotone hws).trans (le_biSup (fun x ↦ toRegularOpen x) hsS))⟩
  · have hrv : r ∈ (v : LowerSet P) := (v : LowerSet P).lower' hrq hq
    rw [Heyting.Regular.coe_iSup₂, LowerSet.mem_compl_compl_iff, isDenseBelow_iff] at hrv
    obtain ⟨w, hwr, hw_mem⟩ := hrv r le_rfl
    obtain ⟨s, hsS, hws⟩ := LowerSet.mem_iSup₂_iff.mp hw_mem
    obtain ⟨z, hzw, hzs⟩ := Forcing.compat_iff.mp (mem_toRegularOpen_iff.mp hws w le_rfl)
    exact ⟨s, hsS, Forcing.compat_iff.mpr ⟨z, hzw.trans hwr, hzs⟩⟩

/-- Given `M ⊆ P` and `D ⊆ P`, `q : P` is **`(M, D)`-generic** if `D ∩ M` is predense below `q`. -/
def IsMasterFor (M D : Set P) (q : P) : Prop := IsPredenseBelow q (D ∩ M)

theorem isMasterFor_def (M D : Set P) (q : P) : IsMasterFor M D q = IsPredenseBelow q (D ∩ M) := rfl

@[simp, grind =] theorem isMasterFor_iff {M D : Set P} {q : P} :
    IsMasterFor M D q ↔ ∀ r ≤ q, ∃ s ∈ D ∩ M, Compat r s := Iff.rfl

/-- Strengthening `q' ≤ q` preserves `(M, D)`-genericity. -/
theorem IsMasterFor.mono_cond {M D : Set P} {q q' : P} (hle : q' ≤ q) (h : IsMasterFor M D q) :
    IsMasterFor M D q' := IsPredenseBelow.mono_cond hle h

/-- Enlarging `M ⊆ M'` preserves `(M, D)`-genericity. -/
theorem IsMasterFor.mono_env {M M' D : Set P} {q : P} (hMM' : M ⊆ M') (h : IsMasterFor M D q) :
    IsMasterFor M' D q := IsPredenseBelow.mono h (Set.inter_subset_inter_right D hMM')

/-- `q : P` is an **`(M, 𝒟)`-master condition** if `q` is `(M, D)`-generic for all `D ∈ 𝒟`. -/
def IsMasterCondition (M : Set P) (𝒟 : Set (Set P)) (q : P) : Prop := ∀ D ∈ 𝒟, IsMasterFor M D q

theorem isMasterCondition_def (M : Set P) (𝒟 : Set (Set P)) (q : P) :
    IsMasterCondition M 𝒟 q = ∀ D ∈ 𝒟, IsMasterFor M D q := rfl

@[simp, grind =] theorem isMasterCondition_iff {M : Set P} {𝒟 : Set (Set P)} {q : P} :
    IsMasterCondition M 𝒟 q ↔ ∀ D ∈ 𝒟, ∀ r ≤ q, ∃ s ∈ D ∩ M, Compat r s := Iff.rfl

/-- Strengthening `q' ≤ q` preserves `IsMasterCondition M 𝒟`. -/
theorem IsMasterCondition.mono_cond {M : Set P} {𝒟 : Set (Set P)} {q q' : P} (hle : q' ≤ q)
    (h : IsMasterCondition M 𝒟 q) : IsMasterCondition M 𝒟 q' := fun D hD ↦ (h D hD).mono_cond hle
end MasterAndGame

section ProperClass
/-- A forcing preorder `P : Type u` is **proper** if every family `D : I → Set P` (`I : Type u`) of
dense lower subsets admits a club `𝒞` in `Set.CountableSubset (I ⊕ P)` such that every `Z ∈ 𝒞` and
`p ∈ Z ∩ P` has a `(Z ∩ P, {D i | i ∈ Z ∩ I})`-master strengthening `q ≤ p`. -/
class IsProper (P : Type u) [Preorder P] : Prop where
  /-- Club existence of `(Z ∩ P, {D i | i ∈ Z ∩ I})`-master strengthenings. -/
  exists_club_master :
    ∀ (I : Type u) (D : I → Set P), (∀ i, IsDense (D i)) → (∀ i, IsLowerSet (D i)) →
      ∃ 𝒞 : Set (Set.CountableSubset (I ⊕ P)), Set.CountableSubset.IsClub 𝒞 ∧
        ∀ Z ∈ 𝒞, ∀ p : P, Sum.inr p ∈ Z → ∃ q ≤ p,
          IsMasterCondition (Sum.inr ⁻¹' (Z : Set (I ⊕ P)))
            {D i | i ∈ Sum.inl ⁻¹' (Z : Set (I ⊕ P))} q

@[grind =] theorem isProper_iff (P : Type u) [Preorder P] :
    IsProper P ↔ ∀ (I : Type u) (D : I → Set P), (∀ i, IsDense (D i)) → (∀ i, IsLowerSet (D i)) →
      ∃ 𝒞 : Set (Set.CountableSubset (I ⊕ P)), Set.CountableSubset.IsClub 𝒞 ∧
        ∀ Z ∈ 𝒞, ∀ p : P, Sum.inr p ∈ Z → ∃ q ≤ p,
          IsMasterCondition (Sum.inr ⁻¹' (Z : Set (I ⊕ P)))
            {D i | i ∈ Sum.inl ⁻¹' (Z : Set (I ⊕ P))} q :=
  ⟨fun h ↦ h.exists_club_master, fun h ↦ ⟨h⟩⟩

/-- Propositional equality characterizing `IsProper P`. -/
theorem isProper_def (P : Type u) [Preorder P] :
    IsProper P = (∀ (I : Type u) (D : I → Set P), (∀ i, IsDense (D i)) → (∀ i, IsLowerSet (D i)) →
      ∃ 𝒞 : Set (Set.CountableSubset (I ⊕ P)), Set.CountableSubset.IsClub 𝒞 ∧
        ∀ Z ∈ 𝒞, ∀ p : P, Sum.inr p ∈ Z → ∃ q ≤ p,
          IsMasterCondition (Sum.inr ⁻¹' (Z : Set (I ⊕ P)))
            {D i | i ∈ Sum.inl ⁻¹' (Z : Set (I ⊕ P))} q) :=
  propext (isProper_iff P)

/-- Bundled dense lower (open) subsets of `P`, serving as Player I's moves in Shelah's game. -/
abbrev DenseOpenSet (P : Type u) [Preorder P] : Type u := {D : Set P // IsDense D ∧ IsLowerSet D}

/-- A Player II strategy in **Shelah's properness game** `𝒢_prop(P)` assigns to each stage `n : ℕ`,
prefix `hist : Fin (n + 1) → DenseOpenSet P`, and `k : Fin (n + 1)` a countable subset of
`(hist k).1`. -/
structure ProperStrategy (P : Type u) [Preorder P] where
  /-- Countable subset `B_{n, k}(D_0, …, D_n) ⊆ D_k` chosen by Player II at stage `n`. -/
  move : ∀ (n : ℕ), (Fin (n + 1) → DenseOpenSet P) → Fin (n + 1) → Set P
  /-- Every response set `move n hist k` is countable. -/
  countable_move : ∀ n hist k, (move n hist k).Countable
  /-- Every response set `move n hist k` is contained in `(hist k).1`. -/
  move_subset : ∀ n hist k, move n hist k ⊆ (hist k).val

/-- Two Player II strategies in Shelah's game are equal iff their move functions coincide. -/
@[ext] theorem ProperStrategy.ext {P : Type u} [Preorder P] {σ τ : ProperStrategy P}
    (h : ∀ n hist k, σ.move n hist k = τ.move n hist k) : σ = τ := by
  cases σ; cases τ
  have hmove : _ = _ := funext fun n ↦ funext fun hist ↦ funext fun k ↦ h n hist k
  subst hmove; rfl

/-- A strategy `σ : ProperStrategy P` is **winning from `p₀ : P`** if every play
`D : ℕ → DenseOpenSet P` admits `q ≤ p₀` below which `⋃_{n ≥ k} B_{n, k}` is predense. -/
def ProperStrategy.IsWinningFrom {P : Type u} [Preorder P] (σ : ProperStrategy P) (p₀ : P) : Prop :=
  ∀ D : ℕ → DenseOpenSet P, ∃ q ≤ p₀, ∀ k : ℕ,
    IsPredenseBelow q (⋃ (n : ℕ) (hnk : k ≤ n),
      σ.move n (fun j : Fin (n + 1) ↦ D j.val) ⟨k, Nat.lt_succ_of_le hnk⟩)

theorem ProperStrategy.isWinningFrom_def {P : Type u} [Preorder P] (σ : ProperStrategy P) (p₀ : P) :
    σ.IsWinningFrom p₀ = ∀ D : ℕ → DenseOpenSet P, ∃ q ≤ p₀, ∀ k : ℕ,
      IsPredenseBelow q (⋃ (n : ℕ) (hnk : k ≤ n),
        σ.move n (fun j : Fin (n + 1) ↦ D j.val) ⟨k, Nat.lt_succ_of_le hnk⟩) := rfl

@[simp, grind =] theorem ProperStrategy.isWinningFrom_iff {P : Type u} [Preorder P]
    {σ : ProperStrategy P} {p₀ : P} :
    σ.IsWinningFrom p₀ ↔ ∀ D : ℕ → DenseOpenSet P, ∃ q ≤ p₀, ∀ k : ℕ,
      IsPredenseBelow q (⋃ (n : ℕ) (hnk : k ≤ n),
        σ.move n (fun j : Fin (n + 1) ↦ D j.val) ⟨k, Nat.lt_succ_of_le hnk⟩) := Iff.rfl

/-- Player II has a **winning strategy** in Shelah's properness game starting from `p₀ : P`. -/
def HasWinningProperStrategy (P : Type u) [Preorder P] (p₀ : P) : Prop :=
  ∃ σ : ProperStrategy P, σ.IsWinningFrom p₀

theorem hasWinningProperStrategy_def (P : Type u) [Preorder P] (p₀ : P) :
    HasWinningProperStrategy P p₀ = ∃ σ : ProperStrategy P, σ.IsWinningFrom p₀ := rfl

@[simp, grind =] theorem hasWinningProperStrategy_iff {P : Type u} [Preorder P] {p₀ : P} :
    HasWinningProperStrategy P p₀ ↔ ∃ σ : ProperStrategy P, σ.IsWinningFrom p₀ := Iff.rfl
end ProperClass
/-! ### Boolean countable subsets and Boolean clubs on `[X]^{≤ω}` -/
section BooleanClub
variable {B : Type*} [CompleteBooleanAlgebra B] {X : Type*}
variable (B) in
/-- Ground check `B`-subset `ǎ : X → B` associated with `a : Set X` (`⊤` on `a`, `⊥` on `aᶜ`). -/
noncomputable def bvCheckSet (a : Set X) : X → B :=
  fun x ↦ @ite B (x ∈ a) (Classical.propDecidable (x ∈ a)) ⊤ ⊥

theorem bvCheckSet_def (a : Set X) :
    bvCheckSet B a = fun x ↦ @ite B (x ∈ a) (Classical.propDecidable (x ∈ a)) ⊤ ⊥ := rfl

theorem bvCheckSet_apply (a : Set X) (x : X) :
    bvCheckSet B a x = @ite B (x ∈ a) (Classical.propDecidable (x ∈ a)) ⊤ ⊥ := rfl

@[simp, grind =] theorem bvCheckSet_of_mem {a : Set X} {x : X} (hx : x ∈ a) :
    bvCheckSet B a x = ⊤ := by classical simp [bvCheckSet, hx]

@[simp, grind =] theorem bvCheckSet_of_notMem {a : Set X} {x : X} (hx : x ∉ a) :
    bvCheckSet B a x = ⊥ := by classical simp [bvCheckSet, hx]

@[simp] theorem bvCheckSet_empty : bvCheckSet B (∅ : Set X) = fun _ ↦ ⊥ := by ext x; simp

/-- Boolean inclusion truth value `Sub(μ, ν) = ⨅ x : X, μ x ⇨ ν x` of `μ, ν : X → B`. -/
def bvSub (μ ν : X → B) : B := ⨅ x : X, μ x ⇨ ν x

theorem bvSub_def (μ ν : X → B) : bvSub μ ν = ⨅ x : X, μ x ⇨ ν x := rfl

/-- Adjunction law `b ≤ bvSub μ ν ↔ ∀ x, b ⊓ μ x ≤ ν x`. -/
theorem le_bvSub_iff {b : B} {μ ν : X → B} : b ≤ bvSub μ ν ↔ ∀ x : X, b ⊓ μ x ≤ ν x := by
  rw [bvSub, le_iInf_iff]; exact forall_congr' fun _ ↦ le_himp_iff

@[simp, grind =] theorem bvSub_eq_top_iff {μ ν : X → B} : bvSub μ ν = ⊤ ↔ μ ≤ ν := by
  rw [bvSub, iInf_eq_top]; exact forall_congr' fun _ ↦ himp_eq_top_iff

@[simp] theorem bvSub_self (μ : X → B) : bvSub μ μ = ⊤ := bvSub_eq_top_iff.mpr le_rfl

/-- Boolean extensionality truth value `Eq(μ, ν) = Sub(μ, ν) ⊓ Sub(ν, μ)` of two `B`-subsets. -/
def bvSetEq (μ ν : X → B) : B := bvSub μ ν ⊓ bvSub ν μ

theorem bvSetEq_def (μ ν : X → B) : bvSetEq μ ν = bvSub μ ν ⊓ bvSub ν μ := rfl

@[simp, grind =] theorem bvSetEq_eq_top_iff {μ ν : X → B} : bvSetEq μ ν = ⊤ ↔ μ = ν := by
  rw [bvSetEq, inf_eq_top_iff, bvSub_eq_top_iff, bvSub_eq_top_iff, le_antisymm_iff]

@[simp] theorem bvSetEq_self (μ : X → B) : bvSetEq μ μ = ⊤ := bvSetEq_eq_top_iff.mpr rfl

/-- Countable Boolean union `(⨆ n, μ n)` of a sequence `μ : ℕ → X → B` of `B`-subsets of `X`. -/
def bvOmegaUnion (μ : ℕ → X → B) : X → B := fun x ↦ ⨆ n : ℕ, μ n x

theorem bvOmegaUnion_def (μ : ℕ → X → B) : bvOmegaUnion μ = fun x ↦ ⨆ n : ℕ, μ n x := rfl

@[simp, grind =] theorem bvOmegaUnion_apply (μ : ℕ → X → B) (x : X) :
    bvOmegaUnion μ x = ⨆ n : ℕ, μ n x := rfl

/-- A `B`-subset `μ : X → B` is **`B`-countable** if pairwise disjoint families `W n : Set B` and
maps `g n : W n → X` (`n : ℕ`) cover `μ x` pointwise in `B`. -/
def IsBooleanCountable (μ : X → B) : Prop :=
  ∃ (W : ℕ → Set B) (g : ∀ n, W n → X), (∀ n, (W n).Pairwise Disjoint) ∧
    ∀ x : X, μ x ≤ ⨆ (n : ℕ) (w : W n) (_ : g n w = x), w.val

theorem isBooleanCountable_def (μ : X → B) :
    IsBooleanCountable μ = ∃ (W : ℕ → Set B) (g : ∀ n, W n → X),
      (∀ n, (W n).Pairwise Disjoint) ∧
        ∀ x : X, μ x ≤ ⨆ (n : ℕ) (w : W n) (_ : g n w = x), w.val := rfl

@[simp, grind =] theorem isBooleanCountable_iff {μ : X → B} :
    IsBooleanCountable μ ↔ ∃ (W : ℕ → Set B) (g : ∀ n, W n → X),
      (∀ n, (W n).Pairwise Disjoint) ∧ ∀ x : X, μ x ≤ ⨆ (n : ℕ) (w : W n) (_ : g n w = x), w.val :=
  Iff.rfl

private lemma unpair_witness_le {W : ℕ → ℕ → Set B} {g : ∀ m n, W m n → X}
    {x : X} (m k : ℕ) (w : W m k) (hgw : g m k w = x) :
    w.val ≤ ⨆ (n : ℕ) (u : W (Nat.unpair n).1 (Nat.unpair n).2)
      (_ : g (Nat.unpair n).1 (Nat.unpair n).2 u = x), u.val := by
  refine le_iSup_of_le (Nat.pair m k) ?_
  refine (?_ : ∀ p : ℕ × ℕ, p = (m, k) →
    w.val ≤ ⨆ (u : W p.1 p.2) (_ : g p.1 p.2 u = x), u.val) _ (Nat.unpair_pair m k)
  rintro _ rfl; exact le_iSup₂_of_le w hgw le_rfl

/-- Countable suprema `bvOmegaUnion μ` of `B`-countable subsets remain `B`-countable. -/
theorem isBooleanCountable_bvOmegaUnion {μ : ℕ → X → B}
    (hμ : ∀ m, IsBooleanCountable (μ m)) : IsBooleanCountable (bvOmegaUnion μ) := by
  choose W g hdisj hle using hμ
  exact ⟨fun n ↦ W (Nat.unpair n).1 (Nat.unpair n).2,
    fun n w ↦ g (Nat.unpair n).1 (Nat.unpair n).2 w,
    fun n ↦ hdisj (Nat.unpair n).1 (Nat.unpair n).2,
    fun x ↦ iSup_le fun m ↦ (hle m x).trans
      (iSup₂_le fun k w ↦ iSup_le fun hgw ↦ unpair_witness_le m k w hgw)⟩

/-- Binary joins `fun x ↦ μ₁ x ⊔ μ₂ x` of `B`-countable subsets are `B`-countable. -/
theorem isBooleanCountable_sup {μ₁ μ₂ : X → B}
    (h₁ : IsBooleanCountable μ₁) (h₂ : IsBooleanCountable μ₂) :
    IsBooleanCountable (fun x ↦ μ₁ x ⊔ μ₂ x) := by
  have heq : (fun x ↦ μ₁ x ⊔ μ₂ x) = bvOmegaUnion (fun m x ↦ if m = 0 then μ₁ x else μ₂ x) := by
    ext x
    refine le_antisymm (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
      (iSup_le fun m ↦ by dsimp only; split_ifs <;> [exact le_sup_left; exact le_sup_right])
  rw [heq]; exact isBooleanCountable_bvOmegaUnion fun m ↦ by split_ifs <;> assumption

/-- Every ground countable subset `a : Set X` has a `B`-countable check name `bvCheckSet B a`. -/
theorem isBooleanCountable_bvCheckSet {a : Set X} (ha : a.Countable) :
    IsBooleanCountable (bvCheckSet B a) := by
  rcases a.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ ∅, fun _ w ↦ False.elim w.property, fun _ ↦ Set.pairwise_empty _, fun x ↦ by
      simp⟩
  · obtain ⟨e, he⟩ := ha.exists_eq_range hne
    refine ⟨fun _ ↦ {⊤}, fun n _ ↦ e n, fun _ ↦ Set.pairwise_singleton _ _, fun x ↦ ?_⟩
    by_cases hxa : x ∈ a
    · obtain ⟨n, rfl⟩ : x ∈ Set.range e := he ▸ hxa
      exact le_iSup_of_le n (le_iSup₂_of_le ⟨⊤, rfl⟩ rfl le_top)
    · rw [bvCheckSet_of_notMem hxa]; exact bot_le

/-- A map `Φ : (X → B) → B` is a **`B`-club** on `[X]^{≤ω}` if `Φ` is `B`-extensional, closed under
Boolean-ascending `ℕ`-chains of `B`-countable subsets, and cofinal on `B`-countable subsets. -/
def IsBooleanClub (Φ : (X → B) → B) : Prop :=
  (∀ μ ν : X → B, bvSetEq μ ν ⊓ Φ μ ≤ Φ ν) ∧
    (∀ μ : ℕ → X → B, (∀ n, IsBooleanCountable (μ n)) →
      (⨅ n : ℕ, bvSub (μ n) (μ (n + 1))) ⊓ (⨅ n : ℕ, Φ (μ n)) ≤ Φ (bvOmegaUnion μ)) ∧
    (∀ μ : X → B, IsBooleanCountable μ →
      ∃ ν : X → B, IsBooleanCountable ν ∧ bvSub μ ν = ⊤ ∧ Φ ν = ⊤)

theorem isBooleanClub_def (Φ : (X → B) → B) :
    IsBooleanClub Φ = ((∀ μ ν : X → B, bvSetEq μ ν ⊓ Φ μ ≤ Φ ν) ∧
      (∀ μ : ℕ → X → B, (∀ n, IsBooleanCountable (μ n)) →
        (⨅ n : ℕ, bvSub (μ n) (μ (n + 1))) ⊓ (⨅ n : ℕ, Φ (μ n)) ≤ Φ (bvOmegaUnion μ)) ∧
      (∀ μ : X → B, IsBooleanCountable μ →
        ∃ ν : X → B, IsBooleanCountable ν ∧ bvSub μ ν = ⊤ ∧ Φ ν = ⊤)) := rfl

@[simp, grind =] theorem isBooleanClub_iff {Φ : (X → B) → B} :
    IsBooleanClub Φ ↔ (∀ μ ν : X → B, bvSetEq μ ν ⊓ Φ μ ≤ Φ ν) ∧
      (∀ μ : ℕ → X → B, (∀ n, IsBooleanCountable (μ n)) →
        (⨅ n : ℕ, bvSub (μ n) (μ (n + 1))) ⊓ (⨅ n : ℕ, Φ (μ n)) ≤ Φ (bvOmegaUnion μ)) ∧
      (∀ μ : X → B, IsBooleanCountable μ →
        ∃ ν : X → B, IsBooleanCountable ν ∧ bvSub μ ν = ⊤ ∧ Φ ν = ⊤) := Iff.rfl

/-- The constant-`⊤` predicate `fun _ ↦ ⊤` is a `B`-club on `[X]^{≤ω}`. -/
theorem isBooleanClub_const_top : IsBooleanClub (fun _ : X → B ↦ (⊤ : B)) :=
  ⟨fun _ _ ↦ le_top, fun _ _ ↦ le_top, fun μ hμ ↦ ⟨μ, hμ, bvSub_self μ, rfl⟩⟩
end BooleanClub
/-! ### `ccc` and `ω`-closed preorders are proper -/
section Hierarchy
/-- **Properness of `ccc` Posets**: every preordered set satisfying `HasCCC` is proper. -/
theorem HasCCC.isProper {P : Type u} [Preorder P] (hP : HasCCC P) : IsProper P where
  exists_club_master I D hd _ := by
    choose A hAD hA_max using fun i : I ↦ (hd i).exists_maxAntichain_subset
    let g : I ⊕ P → Set.CountableSubset (I ⊕ P)
      | Sum.inl i => .map Sum.inr
          ⟨A i, @HasCCC.countable P _ hP (A i) (isMaxAntichain_compat_iff.mp (hA_max i)).1⟩
      | Sum.inr _ => ⊥
    refine ⟨{Z | ∀ x ∈ Z, g x ≤ Z}, Set.CountableSubset.isClub_forall_mem g,
      fun Z hZ p _ ↦ ⟨p, le_rfl, ?_⟩⟩
    rintro _ ⟨i, hiZ, rfl⟩ r _
    obtain ⟨s, hsA, hrs⟩ := isPredense_iff.mp (isMaxAntichain_compat_iff.mp (hA_max i)).2 r
    exact ⟨s, ⟨hAD i hsA, hZ _ hiZ (Set.CountableSubset.mem_map_iff.mpr ⟨s, hsA, rfl⟩)⟩, hrs⟩

/-- Typeclass instance deriving `IsProper P` from `[HasCCC P]`. -/
instance instIsProperOfHasCCC {P : Type u} [Preorder P] [hP : HasCCC P] : IsProper P := hP.isProper

/-- **Properness of `ω`-Closed Posets**: every `ω`-closed preordered set is proper. -/
theorem IsOmegaClosed.isProper {P : Type u} [Preorder P] (hP : IsOmegaClosed P) : IsProper P where
  exists_club_master I D hd _ := by
    choose σ hσ_le hσ_mem using fun (i : I) (r : P) ↦ isDense_iff.mp (hd i) r
    let h : List (I ⊕ P) → Set.CountableSubset (I ⊕ P)
      | [Sum.inl i, Sum.inr r] => .singleton (Sum.inr (σ i r))
      | _ => ⊥
    refine ⟨Set.CountableSubset.skolemClosedSet h, Set.CountableSubset.isClub_skolemClosedSet h,
      fun Z hZ p hpZ ↦ ?_⟩
    let ZI : Set I := Sum.inl ⁻¹' (Z : Set (I ⊕ P))
    rcases ZI.eq_empty_or_nonempty with hEmpty | hNe
    · exact ⟨p, le_rfl, fun _ ⟨i, hiZ, _⟩ ↦
        False.elim (Set.eq_empty_iff_forall_notMem.mp hEmpty i hiZ)⟩
    · have hZI_cnt : ZI.Countable :=
        (Set.CountableSubset.countable_coe Z).preimage Sum.inl_injective
      obtain ⟨e, he⟩ := hZI_cnt.exists_eq_range hNe
      let seq : ℕ → {r : P // Sum.inr r ∈ Z} := Nat.rec ⟨p, hpZ⟩ fun n cur ↦
        ⟨σ (e n) cur.val, Set.CountableSubset.singleton_le_iff.mp
          (hZ [Sum.inl (e n), Sum.inr cur.val] (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨by change e n ∈ ZI; rw [he]; exact Set.mem_range_self n, cur.property⟩))⟩
      obtain ⟨q, hq⟩ := hP.exists_lowerBound_nat (fun n ↦ (seq n).val)
        (antitone_nat_of_succ_le fun n ↦ hσ_le (e n) (seq n).val)
      refine ⟨q, hq 0, ?_⟩
      rintro _ ⟨i, hiZ, rfl⟩ r hrq
      obtain ⟨n, rfl⟩ : i ∈ Set.range e := he ▸ hiZ
      exact ⟨(seq (n + 1)).val, ⟨hσ_mem (e n) (seq n).val, (seq (n + 1)).property⟩,
        compat_of_le_right (hrq.trans (hq (n + 1)))⟩

/-- Typeclass instance deriving `IsProper P` from `[IsOmegaClosed P]`. -/
instance instIsProperOfIsOmegaClosed {P : Type u} [Preorder P] [hP : IsOmegaClosed P] :
    IsProper P := hP.isProper
end Hierarchy
/-! ### Shelah's Three-Way Properness Equivalence -/
section ThreeWayEquivalence
private def skolemStratMove {P : Type u} [Preorder P] {I : Type v}
    (σ : P → ProperStrategy P) (Dset : I → DenseOpenSet P) (p₀ : P) (n : ℕ)
    (f : Fin (n + 1) → I) : Set.CountableSubset (I ⊕ P) :=
  let hist : Fin (n + 1) → DenseOpenSet P := fun j ↦ Dset (f j)
  Set.CountableSubset.map Sum.inr ⟨⋃ k : Fin (n + 1), (σ p₀).move n hist k,
    Set.countable_iUnion fun k ↦ (σ p₀).countable_move n hist k⟩

/-- In a proper forcing preorder `P`, Player II has a winning strategy in Shelah's properness game
from every starting condition `p₀ : P`. -/
theorem IsProper.hasWinningProperStrategy {P : Type u} [Preorder P] [hP : IsProper P] (p₀ : P) :
    HasWinningProperStrategy P p₀ := by
  obtain ⟨𝒞, h𝒞_club, h𝒞_master⟩ :=
    hP.exists_club_master (DenseOpenSet P) (fun D ↦ D.val) (fun D ↦ D.property.1)
        (fun D ↦ D.property.2)
  choose pick hpick_mem hpick_le using fun a ↦ h𝒞_club.isCofinal a
  let envSeq : ∀ n : ℕ, (Fin (n + 1) → DenseOpenSet P) →
      Set.CountableSubset (DenseOpenSet P ⊕ P) := Nat.rec
    (fun hist ↦ pick (.singleton (Sum.inr p₀) ⊔ .singleton (Sum.inl (hist 0))))
    (fun n prev hist ↦ pick (prev (fun j : Fin (n + 1) ↦ hist j.castSucc) ⊔
      .singleton (Sum.inl (hist (Fin.last (n + 1))))))
  let tr (n : ℕ) (hist : Fin (n + 1) → DenseOpenSet P) : Set.CountableSubset P :=
    Set.CountableSubset.comap Sum.inr Sum.inr_injective (envSeq n hist)
  let σ : ProperStrategy P :=
    { move := fun n hist k ↦ (hist k).val ∩ (tr n hist : Set P)
      countable_move := fun n hist _ ↦
        (Set.CountableSubset.countable_coe (tr n hist)).mono Set.inter_subset_right
      move_subset := fun _ _ _ ↦ Set.inter_subset_left }
  refine ⟨σ, fun D ↦ ?_⟩
  let Zseq : ℕ → Set.CountableSubset (DenseOpenSet P ⊕ P) :=
    fun n ↦ envSeq n (fun j : Fin (n + 1) ↦ D j.val)
  have hZ_mono : Monotone Zseq := monotone_nat_of_le_succ fun n ↦
    le_sup_left.trans (hpick_le (Zseq n ⊔ .singleton (Sum.inl (D (n + 1)))))
  let Z := Set.CountableSubset.omegaSup Zseq
  have hp₀_Z : Sum.inr p₀ ∈ Z := Set.CountableSubset.le_omegaSup Zseq 0
    (Set.CountableSubset.singleton_le_iff.mp (le_sup_left.trans (hpick_le _)))
  have hD_Z : ∀ k : ℕ, Sum.inl (D k) ∈ Z := fun k ↦ Set.CountableSubset.le_omegaSup Zseq k
    (by cases k <;> exact Set.CountableSubset.singleton_le_iff.mp (le_sup_right.trans (hpick_le _)))
  obtain ⟨q, hqp₀, hmaster⟩ := h𝒞_master Z
    (h𝒞_club.isOmegaChainClosed Zseq hZ_mono fun n ↦ by cases n <;> exact hpick_mem _) p₀ hp₀_Z
  refine ⟨q, hqp₀, fun k r hrq ↦ ?_⟩
  obtain ⟨s, ⟨hsD, hsZ⟩, hrs⟩ := hmaster (D k).val ⟨D k, hD_Z k, rfl⟩ r hrq
  obtain ⟨m, hsm⟩ := Set.CountableSubset.mem_omegaSup_iff.mp hsZ
  exact ⟨s, Set.mem_iUnion₂.mpr ⟨max m k, le_max_right m k,
    ⟨hsD, hZ_mono (le_max_left m k) hsm⟩⟩, hrs⟩

/-- Existence of winning Player II strategies from every `p₀ : P` yields a finitary Skolem club of
master envelopes over an index type `I : Type v` in **any** universe `v`. -/
theorem exists_club_master_of_forall_hasWinningProperStrategy {P : Type u} [Preorder P]
    (hwin : ∀ p₀ : P, HasWinningProperStrategy P p₀)
    (I : Type v) (D : I → Set P) (hd : ∀ i, IsDense (D i)) (hlow : ∀ i, IsLowerSet (D i)) :
    ∃ 𝒞 : Set (Set.CountableSubset (I ⊕ P)), Set.CountableSubset.IsClub 𝒞 ∧
      ∀ Z ∈ 𝒞, ∀ p : P, Sum.inr p ∈ Z → ∃ q ≤ p,
        IsMasterCondition (Sum.inr ⁻¹' (Z : Set (I ⊕ P)))
          {D i | i ∈ Sum.inl ⁻¹' (Z : Set (I ⊕ P))} q := by
  choose σ hσ using hwin
  let Dset : I → DenseOpenSet P := fun i ↦ ⟨D i, hd i, hlow i⟩
  let skolemFn : List (I ⊕ P) → Set.CountableSubset (I ⊕ P)
    | Sum.inr p₀ :: Sum.inl i₀ :: rest =>
      let is : List I := rest.map fun | Sum.inl i => i | Sum.inr _ => i₀
      skolemStratMove σ Dset p₀ is.length (fun j ↦ (i₀ :: is).getD j.val i₀)
    | _ => ⊥
  refine ⟨Set.CountableSubset.skolemClosedSet skolemFn,
    Set.CountableSubset.isClub_skolemClosedSet skolemFn, fun Z hZ p₀ hp₀Z ↦ ?_⟩
  let ZI : Set I := Sum.inl ⁻¹' (Z : Set (I ⊕ P))
  rcases ZI.eq_empty_or_nonempty with hEmpty | hNe
  · exact ⟨p₀, le_rfl, fun _ ⟨i, hiZ, _⟩ ↦
      False.elim (Set.eq_empty_iff_forall_notMem.mp hEmpty i hiZ)⟩
  · have hZI_cnt : ZI.Countable := (Set.CountableSubset.countable_coe Z).preimage Sum.inl_injective
    obtain ⟨e, he⟩ := hZI_cnt.exists_eq_range hNe
    obtain ⟨q, hqp₀, hq_win⟩ := hσ p₀ (fun m ↦ Dset (e m))
    refine ⟨q, hqp₀, ?_⟩
    rintro _ ⟨i, hiZ, rfl⟩ r hrq
    obtain ⟨k, rfl⟩ : i ∈ Set.range e := he ▸ hiZ
    obtain ⟨s, hsU, hrs⟩ := hq_win k r hrq
    obtain ⟨n, hkn, hs_move⟩ := Set.mem_iUnion₂.mp hsU
    refine ⟨s, ⟨(σ p₀).move_subset n _ ⟨k, Nat.lt_succ_of_le hkn⟩ hs_move, ?_⟩, hrs⟩
    let tail : List (I ⊕ P) := (List.range n).map (fun m ↦ Sum.inl (e (m + 1)))
    let u : List (I ⊕ P) := Sum.inr p₀ :: Sum.inl (e 0) :: tail
    apply hZ u fun x hx ↦ by
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact hp₀Z
      · rcases List.mem_cons.mp hx1 with rfl | hxtail
        · change e 0 ∈ ZI; rw [he]; exact Set.mem_range_self 0
        · rcases List.mem_map.mp hxtail with ⟨m, _, rfl⟩
          change e (m + 1) ∈ ZI; rw [he]; exact Set.mem_range_self (m + 1)
    have hmap : (tail.map fun | Sum.inl i => i | Sum.inr _ => e 0) =
        (List.range n).map (fun m ↦ e (m + 1)) := by simp [tail, List.map_map]
    dsimp only [u, skolemFn]; rw [hmap]
    have hEq : ∀ (L : List I) (m : ℕ), L.length = m → (∀ idx : ℕ, (e 0 :: L).getD idx (e 0) =
        if idx < m + 1 then e idx else e 0) →
        skolemStratMove σ Dset p₀ L.length (fun j ↦ (e 0 :: L).getD j.val (e 0)) =
        skolemStratMove σ Dset p₀ m (fun j : Fin (m + 1) ↦ e j.val) := by
      rintro L _ rfl hget; congr 1; ext j
      rw [hget j.val, ite_eq_left_iff.mpr fun h ↦ False.elim (h j.isLt)]
    rw [hEq ((List.range n).map (fun m ↦ e (m + 1))) n (by simp) (fun
      | 0 => by simp
      | idx + 1 => by
        by_cases hlt : idx < n
        · simp [Nat.succ_lt_succ hlt]
        · simp [show ¬ idx + 1 < n + 1 from fun h ↦ hlt (Nat.lt_of_succ_lt_succ h)])]
    exact Set.CountableSubset.mem_map_iff.mpr
      ⟨s, Set.mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_of_le hkn⟩, hs_move⟩, rfl⟩

/-- **Universe-Polymorphic Master-Club Existence**: if `P : Type u` is proper, then every family
`D : I → Set P` (`I : Type v`) of dense open subsets admits a club of master envelopes. -/
theorem IsProper.exists_club_master_univ {P : Type u} [Preorder P] [IsProper P]
    (I : Type v) (D : I → Set P) (hd : ∀ i, IsDense (D i)) (hlow : ∀ i, IsLowerSet (D i)) :
    ∃ 𝒞 : Set (Set.CountableSubset (I ⊕ P)), Set.CountableSubset.IsClub 𝒞 ∧
      ∀ Z ∈ 𝒞, ∀ p : P, Sum.inr p ∈ Z → ∃ q ≤ p,
        IsMasterCondition (Sum.inr ⁻¹' (Z : Set (I ⊕ P)))
          {D i | i ∈ Sum.inl ⁻¹' (Z : Set (I ⊕ P))} q :=
  exists_club_master_of_forall_hasWinningProperStrategy IsProper.hasWinningProperStrategy I D hd
    hlow

private def bcDecisionSet {P : Type*} [Preorder P] (S : Set (RegularOpenAlgebra P)) : Set P :=
  {r : P | (∃ w ∈ S, toRegularOpen r ≤ w) ∨ toRegularOpen r ≤ (sSup S)ᶜ}

private lemma isLowerSet_bcDecisionSet {P : Type*} [Preorder P] (S : Set (RegularOpenAlgebra P)) :
    IsLowerSet (bcDecisionSet S) := fun _ _ hrs hr ↦
  hr.elim (fun ⟨w, hwS, hrw⟩ ↦ Or.inl ⟨w, hwS, (toRegularOpen.monotone hrs).trans hrw⟩)
    (fun hrc ↦ Or.inr ((toRegularOpen.monotone hrs).trans hrc))

private lemma isDense_bcDecisionSet {P : Type*} [Preorder P] (S : Set (RegularOpenAlgebra P)) :
    IsDense (bcDecisionSet S) := isDense_iff.mpr fun p ↦ by
  by_cases hbot : toRegularOpen p ⊓ sSup S = ⊥
  · exact ⟨p, le_rfl, Or.inr (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hbot))⟩
  · rw [sSup_eq_iSup', inf_iSup_eq] at hbot
    have hne : ∃ w : S, toRegularOpen p ⊓ w.val ≠ ⊥ := by
      by_contra! hall; exact hbot (iSup_eq_bot.mpr hall)
    obtain ⟨⟨w, hwS⟩, hpw⟩ := hne
    obtain ⟨r, hr⟩ := exists_toRegularOpen_le hpw
    obtain ⟨s, hsr, hsp⟩ := Forcing.compat_iff.mp
      (toRegularOpen_le_iff.mp (hr.trans inf_le_left) r le_rfl)
    exact ⟨s, hsp, Or.inl ⟨w, hwS, (toRegularOpen.monotone hsr).trans (hr.trans inf_le_right)⟩⟩

private lemma stationary_chain_le_phi {B X : Type*} [CompleteBooleanAlgebra B]
    {Φ : (X → B) → B} (hΦ : IsBooleanClub Φ) {u : B} {a : Set X}
    (seq : ℕ → X → B) (hbc : ∀ k, IsBooleanCountable (seq k))
    (hstep : ∀ k, seq k ≤ seq (k + 1)) (htop : ∀ k, Φ (seq k) = ⊤)
    (hsub : ∀ k, u ≤ bvSub (seq k) (bvCheckSet B a))
    (hcov : bvCheckSet B a ≤ bvOmegaUnion seq) : u ≤ Φ (bvCheckSet B a) := by
  have hPhi_top : Φ (bvOmegaUnion seq) = ⊤ := top_unique <| by
    have h1 : (⨅ k : ℕ, bvSub (seq k) (seq (k + 1))) = ⊤ :=
      iInf_eq_top.mpr fun k ↦ bvSub_eq_top_iff.mpr (hstep k)
    have h2 : (⨅ k : ℕ, Φ (seq k)) = ⊤ := iInf_eq_top.mpr htop
    calc (⊤ : B) = (⨅ k, bvSub (seq k) (seq (k + 1))) ⊓ ⨅ k, Φ (seq k) := by
          rw [h1, h2, top_inf_eq]
      _ ≤ Φ (bvOmegaUnion seq) := hΦ.2.1 seq hbc
  have hu_eq : u ≤ bvSetEq (bvOmegaUnion seq) (bvCheckSet B a) :=
    le_inf (le_bvSub_iff.mpr fun x ↦ by
      rw [bvOmegaUnion_apply, inf_iSup_eq]
      exact iSup_le fun k ↦ le_bvSub_iff.mp (hsub k) x)
      (le_top.trans_eq (bvSub_eq_top_iff.mpr hcov).symm)
  calc u = u ⊓ ⊤ := (inf_top_eq u).symm
    _ ≤ bvSetEq (bvOmegaUnion seq) (bvCheckSet B a) ⊓ Φ (bvOmegaUnion seq) := by
      rw [← hPhi_top]; exact inf_le_inf_right _ hu_eq
    _ ≤ Φ (bvCheckSet B a) := hΦ.1 _ _

/-- **Universe-Polymorphic Stationary Preservation**: every proper preorder `P : Type u` preserves
all stationary `𝒮 ⊆ [X]^{≤ω}` (`X : Type v`) against `RegularOpenAlgebra P`-clubs. -/
theorem IsProper.preserves_stationary_univ {P : Type u} [Preorder P] [IsProper P]
    (X : Type v) (𝒮 : Set (Set.CountableSubset X)) (h𝒮 : Set.CountableSubset.IsStationary 𝒮)
    (Φ : (X → RegularOpenAlgebra P) → RegularOpenAlgebra P) (hΦ : IsBooleanClub Φ) (p : P) :
    ∃ q ≤ p, ∃ a ∈ 𝒮, toRegularOpen q ≤ Φ (bvCheckSet (RegularOpenAlgebra P) (a : Set X)) := by
  let B := RegularOpenAlgebra P
  let Qbc := {μ : X → B // IsBooleanCountable μ}
  choose ν hν_bc hν_sub hν_top using fun μ : Qbc ↦ hΦ.2.2 μ.val μ.property
  choose W g hW_disj hW_le using fun μ : Qbc ↦ μ.property
  let I : Type (max u v) := Qbc × ULift.{max u v} ℕ
  let D : I → Set P := fun idx ↦ bcDecisionSet (W idx.1 idx.2.down)
  obtain ⟨𝒞₀, h𝒞₀_club, h𝒞₀_master⟩ := IsProper.exists_club_master_univ I D
    (fun _ ↦ isDense_bcDecisionSet _) (fun _ ↦ isLowerSet_bcDecisionSet _)
  let Y : Type (max u v) := X ⊕ (I ⊕ P)
  let μEmpty : Qbc := ⟨bvCheckSet B ∅, isBooleanCountable_bvCheckSet Set.countable_empty⟩
  let μSing (x : X) : Qbc :=
    ⟨bvCheckSet B {x}, isBooleanCountable_bvCheckSet (Set.countable_singleton x)⟩
  let μSup (μ₁ μ₂ : Qbc) : Qbc :=
      ⟨fun x ↦ μ₁.val x ⊔ μ₂.val x, isBooleanCountable_sup μ₁.property μ₂.property⟩
  let νQbc (μ : Qbc) : Qbc := ⟨ν μ, hν_bc μ⟩
  let evalSet (μ : Qbc) (n : ℕ) (d : P) : Set X :=
    {x : X | ∃ w : W μ n, toRegularOpen d ≤ w.val ∧ g μ n w = x}
  have heval_cnt : ∀ μ n d, (evalSet μ n d).Countable := fun μ n d ↦
    Set.Subsingleton.countable fun x₁ ⟨w₁, hw₁, hx₁⟩ x₂ ⟨w₂, hw₂, hx₂⟩ ↦ by
      have hweq : w₁ = w₂ := Subtype.ext <| by
        by_contra hne
        exact toRegularOpen_ne_bot d
          (le_bot_iff.mp ((le_inf hw₁ hw₂).trans_eq (disjoint_iff.mp
              (hW_disj μ n w₁.property w₂.property hne))))
      exact hx₁.symm.trans (congrArg (g μ n) hweq |>.trans hx₂)
  let natEmbed (n : ℕ) : Set.CountableSubset Y :=
    .singleton (Sum.inr (Sum.inl (μEmpty, ULift.up n)))
  let cBase : Set.CountableSubset Y :=
    .singleton (Sum.inr (Sum.inr p)) ⊔ Set.CountableSubset.omegaSup natEmbed
  let skolemY : List Y → Set.CountableSubset Y
    | [] => cBase
    | [Sum.inl x] => .singleton (Sum.inr (Sum.inl (μSing x, ULift.up 0)))
    | [Sum.inr (Sum.inl (μ, _))] => .singleton (Sum.inr (Sum.inl (νQbc μ, ULift.up 0))) ⊔
        Set.CountableSubset.omegaSup (fun n ↦ .singleton (Sum.inr (Sum.inl (μ, ULift.up n))))
    | [Sum.inr (Sum.inl (μ₁, _)), Sum.inr (Sum.inl (μ₂, _))] =>
      .singleton (Sum.inr (Sum.inl (μSup μ₁ μ₂, ULift.up 0)))
    | [Sum.inr (Sum.inl (μ, k)), Sum.inr (Sum.inr d)] =>
      Set.CountableSubset.map Sum.inl ⟨evalSet μ k.down d, heval_cnt μ k.down d⟩
    | _ => ⊥
  obtain ⟨Z, hZ_𝒮, hZ_𝒞₀, hZ_sk⟩ :=
    ((Set.CountableSubset.isStationary_preimage_comap_iff (π := (Sum.inl : X → Y))
      Sum.inl_injective).mpr h𝒮) _
      ((h𝒞₀_club.preimage_comap (π := (Sum.inr : I ⊕ P → Y)) Sum.inr_injective).inter
        (Set.CountableSubset.isClub_skolemClosedSet skolemY))
  let a : Set.CountableSubset X := Set.CountableSubset.comap Sum.inl Sum.inl_injective Z
  let ZIP : Set.CountableSubset (I ⊕ P) := Set.CountableSubset.comap Sum.inr Sum.inr_injective Z
  have hcBase_le : cBase ≤ Z := hZ_sk [] (by simp)
  have hp_Z : Sum.inr p ∈ ZIP := by
    change Sum.inr (Sum.inr p) ∈ Z
    exact Set.CountableSubset.singleton_le_iff.mp (le_sup_left.trans hcBase_le)
  obtain ⟨q, hqp, hq_master⟩ := h𝒞₀_master ZIP hZ_𝒞₀ p hp_Z
  have hmemQ (μ : Qbc) : (∃ m : ℕ, Sum.inr (Sum.inl (μ, ULift.up m)) ∈ Z) →
      ∀ n : ℕ, Sum.inr (Sum.inl (μ, ULift.up n)) ∈ Z := fun ⟨m, hm⟩ n ↦
    Set.CountableSubset.singleton_le_iff.mp ((Set.CountableSubset.le_omegaSup _ n).trans
      (le_sup_right.trans (hZ_sk [Sum.inr (Sum.inl (μ, ULift.up m))] (by simpa using hm))))
  have hsub_a (μ : Qbc) (hμZ : ∃ m : ℕ, Sum.inr (Sum.inl (μ, ULift.up m)) ∈ Z) :
      toRegularOpen q ≤ bvSub μ.val (bvCheckSet B (a : Set X)) := le_bvSub_iff.mpr fun x ↦ by
    by_cases hxa : x ∈ (a : Set X)
    · rw [bvCheckSet_of_mem hxa]; exact le_top
    · rw [bvCheckSet_of_notMem hxa, le_bot_iff]
      have hcap : toRegularOpen q ⊓ μ.val x ≤
          ⨆ (n : ℕ) (w : W μ n) (_ : g μ n w = x), toRegularOpen q ⊓ w.val := by
        simpa only [inf_iSup_eq] using inf_le_inf_left (toRegularOpen q) (hW_le μ x)
      refine le_bot_iff.mp (hcap.trans (iSup_le fun n ↦ iSup_le fun w ↦ iSup_le fun hgw ↦ ?_))
      have hnZ : Sum.inl (μ, ULift.up n) ∈ ZIP := hmemQ μ hμZ n
      have hq_w : toRegularOpen q ⊓ w.val ≤
          ⨆ d ∈ D (μ, ULift.up n) ∩ (Sum.inr ⁻¹' (ZIP : Set (I ⊕ P))), toRegularOpen d ⊓ w.val := by
        simpa only [iSup_inf_eq] using inf_le_inf_right w.val
          (isPredenseBelow_iff_toRegularOpen_le_biSup.mp
            (hq_master (D (μ, ULift.up n)) ⟨(μ, ULift.up n), hnZ, rfl⟩))
      refine hq_w.trans (iSup₂_le fun d ⟨hdD, hdZ⟩ ↦ ?_)
      rcases hdD with ⟨w', hw'W, hdw'⟩ | hdc
      · by_cases hww' : w.val = w'
        · refine False.elim (hxa ?_)
          have hcl := hZ_sk [Sum.inr (Sum.inl (μ, ULift.up n)), Sum.inr (Sum.inr d)] (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨hnZ, hdZ⟩)
          exact hcl (Set.CountableSubset.mem_map_iff.mpr
            ⟨x, ⟨w, hdw'.trans_eq hww'.symm, hgw⟩, rfl⟩)
        · exact (inf_le_inf_right w.val hdw').trans_eq
            (disjoint_iff.mp (hW_disj μ n hw'W w.property (Ne.symm hww')))
      · exact (inf_le_inf hdc (le_sSup w.property)).trans_eq compl_inf_eq_bot
  have hSing_Z : ∀ x ∈ a, ∃ m : ℕ, Sum.inr (Sum.inl (μSing x, ULift.up m)) ∈ Z := fun x hxa ↦
    ⟨0, Set.CountableSubset.singleton_le_iff.mp (hZ_sk [Sum.inl x]
      (by simpa using Set.CountableSubset.mem_comap_iff.mp hxa))⟩
  have hSup_Z (μ₁ μ₂ : Qbc) : (∃ m, Sum.inr (Sum.inl (μ₁, ULift.up m)) ∈ Z) →
      (∃ m, Sum.inr (Sum.inl (μ₂, ULift.up m)) ∈ Z) →
      ∃ m, Sum.inr (Sum.inl (μSup μ₁ μ₂, ULift.up m)) ∈ Z := fun ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦
    ⟨0, Set.CountableSubset.singleton_le_iff.mp
      (hZ_sk [Sum.inr (Sum.inl (μ₁, ULift.up m₁)), Sum.inr (Sum.inl (μ₂, ULift.up m₂))] (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨hm₁, hm₂⟩))⟩
  have hν_Z (μ : Qbc) : (∃ m, Sum.inr (Sum.inl (μ, ULift.up m)) ∈ Z) →
      ∃ m, Sum.inr (Sum.inl (νQbc μ, ULift.up m)) ∈ Z := fun ⟨m, hm⟩ ↦
    ⟨0, Set.CountableSubset.singleton_le_iff.mp
      (le_sup_left.trans (hZ_sk [Sum.inr (Sum.inl (μ, ULift.up m))] (by simpa using hm)))⟩
  rcases (a : Set X).eq_empty_or_nonempty with ha_empty | ha_ne
  · let seqQ : ℕ → {μ : Qbc // ∃ m : ℕ, Sum.inr (Sum.inl (μ, ULift.up m)) ∈ Z} :=
      Nat.rec ⟨νQbc μEmpty, hν_Z μEmpty ⟨0, Set.CountableSubset.singleton_le_iff.mp
        ((Set.CountableSubset.le_omegaSup natEmbed 0).trans (le_sup_right.trans hcBase_le))⟩⟩
        fun _ prev ↦ ⟨νQbc prev.val, hν_Z prev.val prev.property⟩
    refine ⟨q, hqp, a, hZ_𝒮, stationary_chain_le_phi hΦ (fun k ↦ (seqQ k).val.val)
      (fun k ↦ (seqQ k).val.property) (fun k ↦ bvSub_eq_top_iff.mp (hν_sub (seqQ k).val))
      (fun k ↦ by cases k <;> exact hν_top _) (fun k ↦ hsub_a (seqQ k).val (seqQ k).property) ?_⟩
    rw [ha_empty]; intro x; simp
  · obtain ⟨ea, hea⟩ := (Set.CountableSubset.countable_coe a).exists_eq_range ha_ne
    have hea_mem (k : ℕ) : ea k ∈ a := show ea k ∈ (a : Set X) from hea ▸ Set.mem_range_self k
    let seqQ : ℕ → {μ : Qbc // ∃ m : ℕ, Sum.inr (Sum.inl (μ, ULift.up m)) ∈ Z} :=
      Nat.rec ⟨νQbc (μSing (ea 0)), hν_Z _ (hSing_Z (ea 0) (hea_mem 0))⟩ fun k prev ↦
        ⟨νQbc (μSup prev.val (μSing (ea (k + 1)))),
          hν_Z _ (hSup_Z _ _ prev.property (hSing_Z (ea (k + 1)) (hea_mem (k + 1))))⟩
    refine ⟨q, hqp, a, hZ_𝒮, stationary_chain_le_phi hΦ (fun k ↦ (seqQ k).val.val)
      (fun k ↦ (seqQ k).val.property)
      (fun k x ↦ le_sup_left.trans
        (bvSub_eq_top_iff.mp (hν_sub (μSup (seqQ k).val (μSing (ea (k + 1))))) x))
      (fun k ↦ by cases k <;> exact hν_top _) (fun k ↦ hsub_a (seqQ k).val
          (seqQ k).property) fun x ↦ ?_⟩
    by_cases hxa : x ∈ (a : Set X)
    · obtain ⟨k, rfl⟩ : x ∈ Set.range ea := hea ▸ hxa
      rw [bvCheckSet_of_mem hxa]
      refine le_iSup_of_le k ?_
      cases k with
      | zero =>
        exact (by simp [μSing] : (⊤ : B) ≤ (μSing (ea 0)).val (ea 0)).trans
          (bvSub_eq_top_iff.mp (hν_sub (μSing (ea 0))) (ea 0))
      | succ k =>
        exact (by simp [μSing] : (⊤ : B) ≤ (μSing (ea (k + 1))).val (ea (k + 1))).trans
          (le_sup_right.trans
            (bvSub_eq_top_iff.mp (hν_sub (μSup (seqQ k).val (μSing (ea (k + 1))))) (ea (k + 1))))
    · rw [bvCheckSet_of_notMem hxa]; exact bot_le

private def partitionClubPred {P : Type*} [Preorder P] {I : Type*} (A : I → Set P)
    (μ : I ⊕ P → RegularOpenAlgebra P) : RegularOpenAlgebra P :=
  ⨅ i : I, μ (Sum.inl i) ⇨ ⨆ d ∈ A i, toRegularOpen d ⊓ μ (Sum.inr d)

private lemma isBooleanClub_partitionClubPred {P : Type*} [Preorder P] {I : Type*}
    {A : I → Set P} (hA : ∀ i, IsMaxAntichain Compat (A i)) :
    IsBooleanClub (partitionClubPred A) := by
  refine ⟨fun μ ν ↦ ?_, fun μ _ ↦ ?_, fun μ hμ ↦ ?_⟩
  · refine le_iInf fun i ↦ le_himp_iff.mpr ?_
    have hsub_ni : bvSetEq μ ν ⊓ ν (Sum.inl i) ≤ μ (Sum.inl i) :=
      (inf_le_inf_right _ inf_le_right).trans (le_bvSub_iff.mp le_rfl (Sum.inl i))
    have h1 : (bvSetEq μ ν ⊓ partitionClubPred A μ) ⊓ ν (Sum.inl i) ≤
        bvSetEq μ ν ⊓ (partitionClubPred A μ ⊓ μ (Sum.inl i)) :=
      le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) ((inf_le_inf inf_le_left le_rfl).trans hsub_ni))
    refine (h1.trans (inf_le_inf_left _ (le_himp_iff.mp (iInf_le _ i)))).trans ?_
    simp_rw [inf_iSup_eq]
    refine iSup₂_le fun d hdA ↦ (le_biSup (fun x ↦ toRegularOpen x ⊓ ν (Sum.inr x)) hdA).trans' ?_
    have hsub_md : bvSetEq μ ν ⊓ μ (Sum.inr d) ≤ ν (Sum.inr d) :=
      (inf_le_inf_right _ inf_le_left).trans (le_bvSub_iff.mp le_rfl (Sum.inr d))
    exact le_inf (inf_le_right.trans inf_le_left) ((inf_le_inf le_rfl inf_le_right).trans hsub_md)
  · refine le_iInf fun i ↦ le_himp_iff.mpr ?_
    rw [bvOmegaUnion_apply, inf_iSup_eq]
    refine iSup_le fun n ↦ ?_
    have hphi_n : (⨅ k : ℕ, partitionClubPred A (μ k)) ≤
        μ n (Sum.inl i) ⇨ ⨆ d ∈ A i, toRegularOpen d ⊓ μ n (Sum.inr d) :=
      (iInf_le (fun k ↦ partitionClubPred A (μ k)) n).trans (iInf_le _ i)
    refine ((inf_le_inf (inf_le_right.trans hphi_n) le_rfl).trans (le_himp_iff.mp le_rfl)).trans
      (iSup₂_le fun d hdA ↦ ?_)
    exact (le_biSup (fun x ↦ toRegularOpen x ⊓ bvOmegaUnion μ (Sum.inr x)) hdA).trans'
      (inf_le_inf_left _ (le_iSup (fun k ↦ μ k (Sum.inr d)) n))
  · obtain ⟨W, g, hdisj, hle⟩ := hμ
    let W' : ℕ → Set (RegularOpenAlgebra P) := fun n ↦
      {u | u ≠ ⊥ ∧ ∃ (w : W n) (i : I) (d : P),
        g n w = Sum.inl i ∧ d ∈ A i ∧ u = w.val ⊓ toRegularOpen d}
    have hW'_disj (n : ℕ) : (W' n).Pairwise Disjoint := fun u₁ hu₁ u₂ hu₂ hne ↦ by
      obtain ⟨_, w₁, i₁, d₁, hg₁, hd₁, rfl⟩ := hu₁
      obtain ⟨_, w₂, i₂, d₂, hg₂, hd₂, rfl⟩ := hu₂
      by_cases hw : w₁.val = w₂.val
      · have hw_sub : w₁ = w₂ := Subtype.ext hw; subst hw_sub
        have hi_eq : i₁ = i₂ := Sum.inl.inj (hg₁.symm.trans hg₂); subst hi_eq
        exact ((isMaxAntichain_compat_iff_partition_of_unity.mp (hA i₁)).2.1 hd₁ hd₂
          fun hd ↦ hne (hd ▸ rfl)).mono inf_le_right inf_le_right
      · exact (hdisj n w₁.property w₂.property hw).mono inf_le_left inf_le_left
    choose wOf iOf dOf hgOf hdOf huOf using fun (n : ℕ) (u : W' n) ↦ u.property.2
    have hdOf_eq (n : ℕ) (u : W' n) (w : W n) (i : I) (d : P)
        (hgw : g n w = Sum.inl i) (hd : d ∈ A i) (hu : u.val = w.val ⊓ toRegularOpen d) :
        d = dOf n u := by
      have hw_eq : w = wOf n u := Subtype.ext <| by
        by_contra hne
        exact u.property.1 (le_bot_iff.mp ((le_inf (hu.trans_le inf_le_left)
          ((huOf n u).trans_le inf_le_left)).trans_eq
          (disjoint_iff.mp (hdisj n w.property (wOf n u).property hne))))
      subst hw_eq
      have hi_eq : i = iOf n u := Sum.inl.inj (hgw.symm.trans (hgOf n u)); subst hi_eq
      by_contra hd_ne
      exact u.property.1 (le_bot_iff.mp ((le_inf (hu.trans_le inf_le_right)
        ((huOf n u).trans_le inf_le_right)).trans_eq (disjoint_iff.mp
        ((isMaxAntichain_compat_iff_partition_of_unity.mp (hA (iOf n u))).2.1
          hd (hdOf n u) hd_ne))))
    let μ' : I ⊕ P → RegularOpenAlgebra P :=
      fun x ↦ ⨆ (n : ℕ) (u : W' n) (_ : (Sum.inr (dOf n u) : I ⊕ P) = x), u.val
    let ν : I ⊕ P → RegularOpenAlgebra P := fun x ↦ μ x ⊔ μ' x
    refine ⟨ν, isBooleanCountable_sup ⟨W, g, hdisj, hle⟩
      ⟨W', fun n u ↦ Sum.inr (dOf n u), hW'_disj, fun _ ↦ le_rfl⟩,
      bvSub_eq_top_iff.mpr fun _ ↦ le_sup_left, iInf_eq_top.mpr fun i ↦ himp_eq_top_iff.mpr ?_⟩
    rw [show ν (Sum.inl i) = μ (Sum.inl i) by simp [ν, μ']]
    have hpart := (isMaxAntichain_compat_iff_partition_of_unity.mp (hA i)).2.2
    calc μ (Sum.inl i) ≤ ⨆ (n : ℕ) (w : W n) (_ : g n w = Sum.inl i), w.val := hle (Sum.inl i)
      _ = ⨆ (n : ℕ) (w : W n) (_ : g n w = Sum.inl i), w.val ⊓ ⨆ d ∈ A i, toRegularOpen d := by
        simp_rw [hpart, inf_top_eq]
      _ ≤ ⨆ d ∈ A i, toRegularOpen d ⊓ ν (Sum.inr d) := by
        refine iSup_le fun n ↦ iSup_le fun w ↦ iSup_le fun hgw ↦ ?_
        simp_rw [inf_iSup_eq]
        refine iSup₂_le fun d hdA ↦ ?_
        by_cases hbot : w.val ⊓ toRegularOpen d = ⊥
        · simp [hbot]
        · let u : W' n := ⟨w.val ⊓ toRegularOpen d, hbot, w, i, d, hgw, hdA, rfl⟩
          have hd_eq : d = dOf n u := hdOf_eq n u w i d hgw hdA rfl
          have hu_le_ν : u.val ≤ ν (Sum.inr d) := by
            refine le_trans ?_ le_sup_right
            exact le_iSup_of_le n (le_iSup₂_of_le u (congrArg Sum.inr hd_eq.symm) le_rfl)
          exact (le_biSup (fun x ↦ toRegularOpen x ⊓ ν (Sum.inr x)) hdA).trans'
            (le_inf inf_le_right hu_le_ν)

private theorem isProper_of_preserves_stationary {P : Type u} [Preorder P]
    (hstat : ∀ (X : Type u) (𝒮 : Set (Set.CountableSubset X)),
      Set.CountableSubset.IsStationary 𝒮 →
      ∀ (Φ : (X → RegularOpenAlgebra P) → RegularOpenAlgebra P), IsBooleanClub Φ →
      ∀ p : P, ∃ q ≤ p, ∃ a ∈ 𝒮,
        toRegularOpen q ≤ Φ (bvCheckSet (RegularOpenAlgebra P) (a : Set X))) :
    IsProper P where
  exists_club_master I D hd _ := by
    by_contra! hnot
    let 𝒮 : Set (Set.CountableSubset (I ⊕ P)) :=
      {Z | ∃ p : P, Sum.inr p ∈ Z ∧ ∀ q ≤ p, ¬ IsMasterCondition (Sum.inr ⁻¹' (Z : Set (I ⊕ P)))
        {D i | i ∈ Sum.inl ⁻¹' (Z : Set (I ⊕ P))} q}
    have h𝒮_stat : Set.CountableSubset.IsStationary 𝒮 :=
      Set.CountableSubset.isStationary_iff.mpr fun 𝒞 h𝒞 ↦
        let ⟨Z, hZ𝒞, p, hpZ, hno⟩ := hnot 𝒞 h𝒞; ⟨Z, ⟨p, hpZ, hno⟩, hZ𝒞⟩
    obtain ⟨_, ⟨p_inh, _, _⟩⟩ := h𝒮_stat.nonempty
    let f : Set.CountableSubset (I ⊕ P) → I ⊕ P := fun Z ↦
      @dite (I ⊕ P) (Z ∈ 𝒮) (Classical.propDecidable (Z ∈ 𝒮))
        (fun hZ ↦ Sum.inr (Classical.choose hZ)) (fun _ ↦ Sum.inr p_inh)
    have hfZ_eq : ∀ {Z : Set.CountableSubset (I ⊕ P)} (hZ : Z ∈ 𝒮),
        f Z = Sum.inr (Classical.choose hZ) := fun hZ ↦ dite_eq_left hZ
    obtain ⟨x₀, h𝒮₀_stat⟩ :=
      Set.CountableSubset.exists_isStationary_fiber_of_isChoiceRegressiveOn h𝒮_stat
        (Set.CountableSubset.isChoiceRegressiveOn_iff.mpr fun _ hZ ↦
          hfZ_eq hZ ▸ (Classical.choose_spec hZ).1)
    obtain ⟨Z_wit, hZ_wit_S, hZ_wit_eq⟩ := h𝒮₀_stat.nonempty
    obtain ⟨p₀, rfl⟩ : ∃ p₀ : P, x₀ = Sum.inr p₀ :=
      ⟨Classical.choose hZ_wit_S, hZ_wit_eq.symm.trans (hfZ_eq hZ_wit_S)⟩
    choose A hAD hA_max using fun i : I ↦ (hd i).exists_maxAntichain_subset
    obtain ⟨q, hqp₀, Z, ⟨hZ_S, hZ_f⟩, hq_phi⟩ :=
      hstat (I ⊕ P) {Z ∈ 𝒮 | f Z = Sum.inr p₀} h𝒮₀_stat (partitionClubPred A)
        (isBooleanClub_partitionClubPred hA_max) p₀
    have hp_eq : Classical.choose hZ_S = p₀ := Sum.inr.inj ((hfZ_eq hZ_S).symm.trans hZ_f)
    refine (Classical.choose_spec hZ_S).2 q (hp_eq ▸ hqp₀) ?_
    rintro _ ⟨i, hiZ, rfl⟩
    change IsPredenseBelow q (D i ∩ (Sum.inr ⁻¹' (Z : Set (I ⊕ P))))
    rw [isPredenseBelow_iff_toRegularOpen_le_biSup]
    have hq_i := hq_phi.trans (iInf_le _ i)
    rw [bvCheckSet_of_mem (show Sum.inl i ∈ (Z : Set (I ⊕ P)) from hiZ), top_himp] at hq_i
    refine hq_i.trans (iSup₂_le fun d hdA ↦ ?_)
    by_cases hdZ : d ∈ Sum.inr ⁻¹' (Z : Set (I ⊕ P))
    · exact inf_le_left.trans (le_biSup (fun s ↦ toRegularOpen s) ⟨hAD i hdA, hdZ⟩)
    · rw [bvCheckSet_of_notMem (show Sum.inr d ∉ (Z : Set (I ⊕ P)) from hdZ), inf_bot_eq]
      exact bot_le

/-- **Shelah's Three-Way Properness Equivalence (`List.TFAE`)**: `IsProper P`, winning strategies in
Shelah's game from all `p₀ : P`, and stationary preservation against `RO(P)`-clubs are
equivalent. -/
theorem isProper_tfae (P : Type u) [Preorder P] : List.TFAE
    [IsProper P, ∀ p₀ : P, HasWinningProperStrategy P p₀,
     ∀ (X : Type u) (𝒮 : Set (Set.CountableSubset X)), Set.CountableSubset.IsStationary 𝒮 →
       ∀ (Φ : (X → RegularOpenAlgebra P) → RegularOpenAlgebra P), IsBooleanClub Φ →
       ∀ p : P, ∃ q ≤ p, ∃ a ∈ 𝒮,
         toRegularOpen q ≤ Φ (bvCheckSet (RegularOpenAlgebra P) (a : Set X))] := by
  tfae_have 1 → 2 := fun hP p₀ ↦ @IsProper.hasWinningProperStrategy P _ hP p₀
  tfae_have 2 → 1 := fun hwin ↦ ⟨exists_club_master_of_forall_hasWinningProperStrategy hwin⟩
  tfae_have 1 → 3 := fun hP X 𝒮 h𝒮 Φ hΦ p ↦
    @IsProper.preserves_stationary_univ P _ hP X 𝒮 h𝒮 Φ hΦ p
  tfae_have 3 → 1 := isProper_of_preserves_stationary
  tfae_finish

/-- Equivalence between `IsProper P` and winning strategies in Shelah's game from all `p₀ : P`. -/
theorem isProper_iff_forall_hasWinningProperStrategy {P : Type u} [Preorder P] :
    IsProper P ↔ ∀ p₀ : P, HasWinningProperStrategy P p₀ := (isProper_tfae P).out 1 2

/-- Equivalence between `IsProper P` and preservation of all stationary subsets of
`Set.CountableSubset X` against `RegularOpenAlgebra P`-clubs. -/
theorem isProper_iff_preserves_stationary {P : Type u} [Preorder P] :
    IsProper P ↔ ∀ (X : Type u) (𝒮 : Set (Set.CountableSubset X)),
      Set.CountableSubset.IsStationary 𝒮 →
      ∀ (Φ : (X → RegularOpenAlgebra P) → RegularOpenAlgebra P), IsBooleanClub Φ →
      ∀ p : P, ∃ q ≤ p, ∃ a ∈ 𝒮,
        toRegularOpen q ≤ Φ (bvCheckSet (RegularOpenAlgebra P) (a : Set X)) :=
  (isProper_tfae P).out 1 3
end ThreeWayEquivalence
/-! ### Complete embedding descent and Boolean completion invariance -/
section EmbeddingsAndInvariance
/-- Pulling back a winning Player II strategy along a complete embedding `i : P → Q`. -/
theorem IsCompleteEmbedding.hasWinningProperStrategy {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] {i : P → Q} (hi : IsCompleteEmbedding i)
    {p₀ : P} (hwinQ : HasWinningProperStrategy Q (i p₀)) : HasWinningProperStrategy P p₀ := by
  obtain ⟨τ, hτ⟩ := hwinQ
  choose A hAD hA_max using fun D : DenseOpenSet P ↦ D.property.1.exists_maxAntichain_subset
  let E : DenseOpenSet P → DenseOpenSet Q := fun D ↦
    ⟨(lowerClosure (i '' A D) : Set Q), isPredense_iff_isDense_lowerClosure.mp
      (hi.isPredense_image (isMaxAntichain_compat_iff.mp (hA_max D)).2),
      (lowerClosure (i '' A D)).lower⟩
  choose aWit haWit_mem haWit_le using
    (fun (D : DenseOpenSet P) (u : (E D).val) ↦
      let ⟨_, ⟨a, ha, rfl⟩, hua⟩ := mem_lowerClosure.mp u.property; ⟨a, ha, hua⟩ :
      ∀ (D : DenseOpenSet P) (u : (E D).val), ∃ a ∈ A D, u.val ≤ i a)
  let σ : ProperStrategy P :=
    { move := fun n hist k ↦
        aWit (hist k) '' {u : (E (hist k)).val | u.val ∈ τ.move n (fun j ↦ E (hist j)) k}
      countable_move := fun n hist k ↦
        ((τ.countable_move n (fun j ↦ E (hist j)) k).preimage Subtype.val_injective).image _
      move_subset := by rintro _ hist k _ ⟨u, _, rfl⟩; exact hAD (hist k) (haWit_mem (hist k) u) }
  refine ⟨σ, fun D ↦ ?_⟩
  obtain ⟨qStar, hqStar_le, hqStar_win⟩ := hτ (fun m ↦ E (D m))
  obtain ⟨p₁, hp₁_red⟩ := hi.exists_isReduct qStar
  obtain ⟨q, hqp₁, hqp₀⟩ := Forcing.compat_iff.mp
    (hi.compat_of_compat (hp₁_red.compat_self.of_le_right hqStar_le))
  refine ⟨q, hqp₀, fun k r hrq ↦ ?_⟩
  obtain ⟨z, hzir, hzqStar⟩ := Forcing.compat_iff.mp (hp₁_red r (hrq.trans hqp₁))
  obtain ⟨c, hcU, hzc⟩ := hqStar_win k z hzqStar
  obtain ⟨n, hkn, hc_move⟩ := Set.mem_iUnion₂.mp hcU
  let u : (E (D k)).val := ⟨c, τ.move_subset n _ ⟨k, Nat.lt_succ_of_le hkn⟩ hc_move⟩
  exact ⟨aWit (D k) u, Set.mem_iUnion₂.mpr ⟨n, hkn, Set.mem_image_of_mem (aWit (D k)) hc_move⟩,
    hi.compat_of_compat ((hzc.of_le_left hzir).of_le_right (haWit_le (D k) u))⟩

/-- **Descent of Properness along Complete Embeddings**: if `i : P → Q` is a complete embedding and
`Q` is proper, then `P` is proper. -/
theorem IsCompleteEmbedding.isProper {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    {i : P → Q} (hi : IsCompleteEmbedding i) [IsProper Q] : IsProper P :=
  isProper_iff_forall_hasWinningProperStrategy.mpr fun p₀ ↦
    hi.hasWinningProperStrategy (IsProper.hasWinningProperStrategy (i p₀))

/-- Pushing forward winning Player II strategies along a dense embedding `i : P → Q`. -/
theorem IsDenseEmbedding.hasWinningProperStrategy_target {P : Type u} {Q : Type v}
    [Preorder P] [Preorder Q] {i : P → Q} (hd : IsDenseEmbedding i)
    (hwinP : ∀ p₀ : P, HasWinningProperStrategy P p₀) (q₀ : Q) : HasWinningProperStrategy Q q₀ := by
  obtain ⟨p₀, hp₀⟩ := hd.exists_le q₀
  obtain ⟨σ, hσ⟩ := hwinP p₀
  let pull : DenseOpenSet Q → DenseOpenSet P := fun E ↦
    ⟨i ⁻¹' E.val, isDense_iff.mpr fun p ↦ by
        obtain ⟨q', hq'ip, hq'E⟩ := isDense_iff.mp E.property.1 (i p)
        obtain ⟨r, hriq'⟩ := hd.exists_le q'
        obtain ⟨s, hsr, hsp⟩ := Forcing.compat_iff.mp
          (hd.compat_of_compat (compat_of_le_right (hriq'.trans hq'ip)))
        exact ⟨s, hsp, E.property.2 ((hd.mono hsr).trans hriq') hq'E⟩,
      fun _ _ hrs hr ↦ E.property.2 (hd.mono hrs) hr⟩
  let τ : ProperStrategy Q :=
    { move := fun n hist k ↦ i '' σ.move n (fun j ↦ pull (hist j)) k
      countable_move := fun n hist k ↦ (σ.countable_move n _ k).image i
      move_subset := by
        rintro n hist k _ ⟨p, hp, rfl⟩; exact σ.move_subset n (fun j ↦ pull (hist j)) k hp }
  refine ⟨τ, fun E ↦ ?_⟩
  obtain ⟨q, hqp₀, hq_win⟩ := hσ (fun m ↦ pull (E m))
  refine ⟨i q, (hd.mono hqp₀).trans hp₀, fun k q' hq'iq ↦ ?_⟩
  obtain ⟨r, hriq'⟩ := hd.exists_le q'
  obtain ⟨r₁, hr₁r, hr₁q⟩ := Forcing.compat_iff.mp
    (hd.compat_of_compat (compat_of_le_right (hriq'.trans hq'iq)))
  obtain ⟨s, hsU, hr₁s⟩ := hq_win k r₁ hr₁q
  obtain ⟨n, hkn, hs_move⟩ := Set.mem_iUnion₂.mp hsU
  exact ⟨i s, Set.mem_iUnion₂.mpr ⟨n, hkn, Set.mem_image_of_mem i hs_move⟩,
    (hd.compat_iff.mpr hr₁s).of_le_left ((hd.mono hr₁r).trans hriq')⟩

/-- **Dense Embedding Invariance of Properness**: if `i : P → Q` is a dense embedding, then `P` is
proper if and only if `Q` is proper. -/
theorem IsDenseEmbedding.isProper_iff {P : Type u} {Q : Type v} [Preorder P] [Preorder Q]
    {i : P → Q} (hd : IsDenseEmbedding i) : IsProper P ↔ IsProper Q :=
  ⟨fun hP ↦ isProper_iff_forall_hasWinningProperStrategy.mpr
      (hd.hasWinningProperStrategy_target fun p₀ ↦ @IsProper.hasWinningProperStrategy P _ hP p₀),
   fun hQ ↦ @IsCompleteEmbedding.isProper P Q _ _ i hd.isCompleteEmbedding hQ⟩

/-- **Boolean Completion Invariance of Properness**: `NonzeroRegularOpen P` (`RO(P)⁺`) is proper if
and only if `P` is proper. -/
theorem isProper_nonzeroRegularOpen_iff {P : Type u} [Preorder P] :
    IsProper (NonzeroRegularOpen P) ↔ IsProper P :=
  (isDenseEmbedding_toNonzeroRegularOpen (P := P)).isProper_iff.symm

/-- **Separative Quotient Invariance of Properness**: `SeparativeQuotient P` is proper if and only
if `P` is proper. -/
theorem isProper_separativeQuotient_iff {P : Type u} [Preorder P] :
    IsProper (SeparativeQuotient P) ↔ IsProper P :=
  (isDenseEmbedding_toSeparativeQuotient (P := P)).isProper_iff.symm
end EmbeddingsAndInvariance
/-! ### Countable ground covering, preservation of `ℵ₁`, and non-properness of `LevyCollapse` -/
section CoveringAndAlephOne
/-- **Countable Ground Covering Theorem**: if `P` is proper, `K` is countable, and each relation
`R k : P → X → Prop` is downward persistent and densely deciding in `P`, then every condition
`p : P` admits `q ≤ p` and `A : Set.CountableSubset X` such that for every `k : K` and `r ≤ q` there
exist `s ≤ r` and `x ∈ A` satisfying `R k s x`. -/
theorem IsProper.exists_countableSubset_covering {P : Type u} [Preorder P] [IsProper P]
    {K : Type v} [Countable K] {X : Type w} (R : K → P → X → Prop)
    (hpersist : ∀ k {p q : P} {x : X}, q ≤ p → R k p x → R k q x)
    (hdense : ∀ k (p : P), ∃ q ≤ p, ∃ x : X, R k q x) (p : P) :
    ∃ q ≤ p, ∃ A : Set.CountableSubset X, ∀ (k : K) (r : P), r ≤ q →
      ∃ s ≤ r, ∃ x ∈ A, R k s x := by
  cases isEmpty_or_nonempty K with
  | inl hEmpty => exact ⟨p, le_rfl, ⊥, fun k ↦ False.elim (hEmpty.false k)⟩
  | inr _ =>
    obtain ⟨e, he⟩ := exists_surjective_nat K
    let D_of : K → DenseOpenSet P := fun k ↦
      ⟨{r : P | ∃ x : X, R k r x}, isDense_iff.mpr (hdense k),
        fun _ _ hle ⟨x, hx⟩ ↦ ⟨x, hpersist k hle hx⟩⟩
    choose xWit hxWit using fun (k : K) (r : (D_of k).val) ↦ r.property
    obtain ⟨σ, hσ⟩ := IsProper.hasWinningProperStrategy p
    obtain ⟨q, hqp, hq_win⟩ := hσ (fun m ↦ D_of (e m))
    let B (m : ℕ) : Set (D_of (e m)).val := Subtype.val ⁻¹' (⋃ (n : ℕ) (hmn : m ≤ n),
      σ.move n (fun j : Fin (n + 1) ↦ D_of (e j.val)) ⟨m, Nat.lt_succ_of_le hmn⟩)
    let A : Set.CountableSubset X := ⟨⋃ m : ℕ, xWit (e m) '' B m, Set.countable_iUnion fun m ↦
      ((Set.countable_iUnion fun n ↦ Set.countable_iUnion fun hmn ↦
        σ.countable_move n _ ⟨m, Nat.lt_succ_of_le hmn⟩).preimage Subtype.val_injective).image _⟩
    refine ⟨q, hqp, A, fun k r hrq ↦ ?_⟩
    obtain ⟨m, rfl⟩ := he k
    obtain ⟨t, htU, hrt⟩ := hq_win m r hrq
    obtain ⟨n, hmn, ht_move⟩ := Set.mem_iUnion₂.mp htU
    have htD : t ∈ (D_of (e m)).val := σ.move_subset n _ ⟨m, Nat.lt_succ_of_le hmn⟩ ht_move
    obtain ⟨s, hsr, hst⟩ := Forcing.compat_iff.mp hrt
    exact ⟨s, hsr, xWit (e m) ⟨t, htD⟩, Set.mem_iUnion.mpr ⟨m, Set.mem_image_of_mem _ htU⟩,
      hpersist (e m) hst (hxWit (e m) ⟨t, htD⟩)⟩

/-- **Non-Collapse of `ℵ₁` (Set-Uncountability Form)**: if `P` is proper, `(Set.univ : Set X)` is
uncountable, and `R : P → ℕ → X → Prop` is single-valued and densely deciding, then every `p : P`
admits `q ≤ p` and `xStar : X` that no `r ≤ q` relates to any `n : ℕ`. -/
theorem IsProper.exists_not_rel_of_not_countable_univ {P : Type u} [Preorder P] [IsProper P]
    {X : Type v} (hX : ¬ (Set.univ : Set X).Countable) (R : P → ℕ → X → Prop)
    (hsingle : ∀ ⦃p₁ p₂ : P⦄ ⦃n : ℕ⦄ ⦃x₁ x₂ : X⦄,
      R p₁ n x₁ → R p₂ n x₂ → x₁ ≠ x₂ → ¬ Compat p₁ p₂)
    (hdense : ∀ (n : ℕ) (p : P), ∃ q ≤ p, ∃ x : X, R q n x) (p : P) :
    ∃ q ≤ p, ∃ xStar : X, ∀ (r : P), r ≤ q → ∀ (n : ℕ), ¬ R r n xStar := by
  let R' : ℕ → P → X → Prop := fun n p' x ↦ ∃ p₀ : P, p' ≤ p₀ ∧ R p₀ n x
  obtain ⟨q, hqp, A, hcov⟩ := IsProper.exists_countableSubset_covering R'
    (fun _ _ _ _ hle ⟨p₀, hp₁, hR⟩ ↦ ⟨p₀, hle.trans hp₁, hR⟩)
    (fun n p₁ ↦ let ⟨q₁, hq₁, x, hx⟩ := hdense n p₁; ⟨q₁, hq₁, x, q₁, le_rfl, hx⟩) p
  have hne : ((Set.univ : Set X) \ (A : Set X)).Nonempty := by
    by_contra hEmpty
    exact hX ((Set.CountableSubset.countable_coe A).mono
      (Set.sdiff_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hEmpty)))
  obtain ⟨xStar, -, hxStar_notMem⟩ := hne
  refine ⟨q, hqp, xStar, fun r hrq n hRr ↦ ?_⟩
  obtain ⟨s, hsr, x, hxA, p₀, hsp₀, hRp₀⟩ := hcov n r hrq
  exact hsingle hRp₀ hRr (fun heq ↦ hxStar_notMem (heq ▸ hxA))
    (Forcing.compat_iff.mpr ⟨s, hsp₀, hsr⟩)

/-- **Non-Collapse of `ℵ₁` (`[Uncountable X]` Form)**: in a proper forcing preorder `P`, no
single-valued densely deciding `R : P → ℕ → X → Prop` forces a surjection onto `[Uncountable X]`. -/
theorem IsProper.exists_not_rel_of_uncountable {P : Type u} [Preorder P] [IsProper P]
    {X : Type v} [Uncountable X] (R : P → ℕ → X → Prop)
    (hsingle : ∀ ⦃p₁ p₂ : P⦄ ⦃n : ℕ⦄ ⦃x₁ x₂ : X⦄,
      R p₁ n x₁ → R p₂ n x₂ → x₁ ≠ x₂ → ¬ Compat p₁ p₂)
    (hdense : ∀ (n : ℕ) (p : P), ∃ q ≤ p, ∃ x : X, R q n x) (p : P) :
    ∃ q ≤ p, ∃ xStar : X, ∀ (r : P), r ≤ q → ∀ (n : ℕ), ¬ R r n xStar :=
  IsProper.exists_not_rel_of_not_countable_univ
    (mt Set.countable_univ_iff.mp Uncountable.not_countable) R hsingle hdense p

/-- **Non-Properness of the Countable Lévy Collapse**: for every uncountable type `X`, the
countable Lévy collapse `LevyCollapse X = Col(ω, X)` is **not** proper. -/
theorem not_isProper_levyCollapse {X : Type u} [Uncountable X] : ¬ IsProper (LevyCollapse X) := by
  intro hProp
  have _ : Nonempty X := by
    by_contra! hEmpty; exact Uncountable.not_countable (α := X) inferInstance
  let R : LevyCollapse X → ℕ → X → Prop :=
    fun r n x ↦ ∃ hn : n ∈ r.toPFun.Dom, r.toPFun.fn n hn = x
  have hsingle : ∀ ⦃p₁ p₂ : LevyCollapse X⦄ ⦃n : ℕ⦄ ⦃x₁ x₂ : X⦄,
      R p₁ n x₁ → R p₂ n x₂ → x₁ ≠ x₂ → ¬ Compat p₁ p₂ := by
    rintro p₁ p₂ n _ _ ⟨hn₁, rfl⟩ ⟨hn₂, rfl⟩ hne hc
    exact hne (fn_eq_of_compat hc n hn₁ hn₂)
  have hdense : ∀ (n : ℕ) (r : LevyCollapse X), ∃ q ≤ r, ∃ x : X, R q n x := fun n r ↦ by
    obtain ⟨q, hqr, hqdom⟩ := isDense_iff.mp (isDense_levyDomSet (X := X) n) r
    exact ⟨q, hqr, q.toPFun.fn n hqdom, hqdom, rfl⟩
  obtain ⟨q, -, xStar, hno⟩ :=
    @IsProper.exists_not_rel_of_uncountable (LevyCollapse X) _ hProp X _ R hsingle hdense ⊤
  obtain ⟨r, hrq, n, hnr, hfn⟩ := isDense_iff.mp (isDense_levyRangeSet xStar) q
  exact hno r hrq n ⟨hnr, hfn⟩
end CoveringAndAlephOne
/-! ### Concrete `[Nontrivial]` positive and negative witnesses -/
section Witnesses
/-- Positive `[Nontrivial]` witness (countable / `ccc`, non-`ω`-closed): `BinaryTreeCond` is
nontrivial and proper. -/
theorem nontrivial_isProper_binaryTreeCond :
    Nontrivial BinaryTreeCond ∧ IsProper BinaryTreeCond := ⟨inferInstance, inferInstance⟩

/-- Positive `[Nontrivial]` witness (`ω`-closed): `AddPoset ℵ₁ (Set ℕ) Bool` is nontrivial and
proper. -/
theorem nontrivial_isProper_addPoset_aleph_one_set_nat :
    Nontrivial (AddPoset (Cardinal.aleph 1) (Set ℕ) Bool) ∧
      IsProper (AddPoset (Cardinal.aleph 1) (Set ℕ) Bool) :=
  ⟨AddPoset.nontrivial_of_one_lt (Cardinal.one_lt_aleph0.trans Cardinal.aleph0_lt_aleph_one),
    inferInstance⟩

/-- Negative `[Nontrivial]` witness: `LevyCollapse (Set ℕ)` is nontrivial and **not** proper. -/
theorem nontrivial_not_isProper_levyCollapse_set_nat :
    Nontrivial (LevyCollapse (Set ℕ)) ∧ ¬ IsProper (LevyCollapse (Set ℕ)) :=
  have : Uncountable (Set ℕ) := ⟨fun _ ↦
    let ⟨e, he⟩ := exists_injective_nat (Set ℕ); Function.cantor_injective e he⟩
  ⟨inferInstance, not_isProper_levyCollapse⟩
end Witnesses
end Forcing
