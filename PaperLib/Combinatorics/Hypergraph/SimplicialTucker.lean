module

public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.Hypergraph.SimplicialChain
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.FieldTheory.Finite.Basic

/-!
# Signed Vectors and Meunier's Discrete `ℤ_p`-Tucker Lemma

This module formalizes `ZMod p`-signed vectors in `(ZMod p ⊔ {0})^n`, their coordinatewise
extension order (`ZMod.SignedLe`) and `ZMod p`-shift action (`ZMod.signedShift`,
`ZMod.signedPosetShift`), and proves Meunier's discrete `ℤ_p`-Tucker lemma
(`ZMod.exists_chain_of_equivariant_labeling`) under standard Lean axioms via the simplicial
join acyclicity and barycentric subdivision of `SimplicialChain` combined with an alternating
target complex and the Smith `(τ, σ)` transfer-obstruction zig-zag. We also provide concrete
`p = 3, n = 2` witnesses and prove sharpness of the threshold `∑ j, α j < n` for every prime `p`.

## Main declarations

- `ZMod.SignedLe`, `ZMod.signedLe_def`, `ZMod.signedLe_iff`, `ZMod.SignedLe.refl`,
  `ZMod.SignedLe.trans`, `ZMod.SignedLe.antisymm`: coordinatewise refinement partial order on
  `Fin n → Option (ZMod p)`.
- `ZMod.signedShift`, `ZMod.signedShift_def`, `ZMod.signedShift_apply`, `ZMod.signedShift_zero`,
  `ZMod.signedShift_add`, `ZMod.isSome_signedShift`, `ZMod.SignedLe.signedShift`: `ZMod p`-shift
  action on signed vectors.
- `ZMod.SignedPoset`, `ZMod.signedPosetShift`, `ZMod.signedPosetShift_def`,
  `ZMod.coe_signedPosetShift`, `ZMod.signedPosetShift_zero`, `ZMod.signedPosetShift_add`:
  the poset of nonzero `ZMod p`-signed vectors and its free `ZMod p`-shift action.
- `ZMod.exists_chain_of_equivariant_labeling`: Meunier's discrete `ℤ_p`-Tucker lemma.
- `ZMod.exists_pair_signedPoset_three_two`, `ZMod.exists_chain_firstCoord_three_two`:
  concrete `p = 3, n = 2, M = 1` witness instantiations.
- `ZMod.exists_equivariant_labeling_no_chain_at_threshold`: sharpness witness at `M = n` and
  `α = fun _ ↦ 1` (`∑ j, α j = n`) for every prime `p` and `n ≥ 1`.

## References

* Saeed Shaebani, *Concerning Two Conjectures of Frick and Jafari*, arXiv:2206.00836 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ZMod

section SignedVectors

/-- Coordinatewise extension order on `ZMod p`-signed vectors `Fin n → Option (ZMod p)`:
`SignedLe x y` holds when every coordinate assigned `some a` in `x` carries `some a` in `y`. -/
def SignedLe {p n : ℕ} (x y : Fin n → Option (ZMod p)) : Prop :=
  ∀ i : Fin n, ∀ a : ZMod p, x i = some a → y i = some a

/-- Unfolding equation for `ZMod.SignedLe`. -/
lemma signedLe_def {p n : ℕ} (x y : Fin n → Option (ZMod p)) :
    SignedLe x y = (∀ i : Fin n, ∀ a : ZMod p, x i = some a → y i = some a) :=
  rfl

@[grind =]
lemma signedLe_iff {p n : ℕ} {x y : Fin n → Option (ZMod p)} :
    SignedLe x y ↔ ∀ i : Fin n, ∀ a : ZMod p, x i = some a → y i = some a :=
  Iff.rfl

/-- Reflexivity of `ZMod.SignedLe`. -/
lemma SignedLe.refl {p n : ℕ} (x : Fin n → Option (ZMod p)) : SignedLe x x :=
  fun _ _ hx ↦ hx

/-- Transitivity of `ZMod.SignedLe`. -/
lemma SignedLe.trans {p n : ℕ} {x y z : Fin n → Option (ZMod p)}
    (hxy : SignedLe x y) (hyz : SignedLe y z) : SignedLe x z :=
  fun i a hx ↦ hyz i a (hxy i a hx)

/-- Antisymmetry of `ZMod.SignedLe`. -/
lemma SignedLe.antisymm {p n : ℕ} {x y : Fin n → Option (ZMod p)}
    (hxy : SignedLe x y) (hyx : SignedLe y x) : x = y := by
  funext i
  cases hx : x i with
  | none =>
    cases hy : y i with
    | none => rfl
    | some b =>
      have hxb := hyx i b hy
      rw [hx] at hxb
      cases hxb
  | some a => exact (hxy i a hx).symm

/-- Coordinatewise `ZMod p`-shift action on signed vectors `Fin n → Option (ZMod p)`, leaving
`none` fixed and mapping `some a` to `some (g + a)`. -/
def signedShift {p n : ℕ} (g : ZMod p) (x : Fin n → Option (ZMod p)) :
    Fin n → Option (ZMod p) :=
  fun i ↦ (x i).map (g + ·)

/-- Unfolding equation for `ZMod.signedShift`. -/
lemma signedShift_def {p n : ℕ} (g : ZMod p) (x : Fin n → Option (ZMod p)) :
    signedShift g x = fun i ↦ (x i).map (g + ·) :=
  rfl

@[simp, grind =]
lemma signedShift_apply {p n : ℕ} (g : ZMod p) (x : Fin n → Option (ZMod p)) (i : Fin n) :
    signedShift g x i = (x i).map (g + ·) :=
  rfl

@[simp]
lemma signedShift_zero {p n : ℕ} (x : Fin n → Option (ZMod p)) :
    signedShift 0 x = x := by
  funext i; rw [signedShift_apply]; cases x i <;> simp

/-- Additive action law for `ZMod.signedShift`. -/
lemma signedShift_add {p n : ℕ} (g h : ZMod p) (x : Fin n → Option (ZMod p)) :
    signedShift (g + h) x = signedShift g (signedShift h x) := by
  funext i; simp only [signedShift_apply]; cases x i <;> simp [add_assoc]

/-- `ZMod.signedShift` preserves which coordinates are assigned (`Option.isSome`). -/
lemma isSome_signedShift {p n : ℕ} (g : ZMod p) (x : Fin n → Option (ZMod p)) (i : Fin n) :
    (signedShift g x i).isSome = (x i).isSome := by
  simp

/-- `ZMod.signedShift` preserves the refinement order `ZMod.SignedLe`. -/
lemma SignedLe.signedShift {p n : ℕ} {x y : Fin n → Option (ZMod p)}
    (hxy : SignedLe x y) (g : ZMod p) :
    SignedLe (ZMod.signedShift g x) (ZMod.signedShift g y) := by
  intro i b hbx
  rw [signedShift_apply, Option.map_eq_some_iff] at hbx ⊢
  rcases hbx with ⟨a, hxa, rfl⟩
  exact ⟨a, hxy i a hxa, rfl⟩

/-- The poset of nonzero `ZMod p`-signed vectors in `(ZMod p ⊔ {0})^n \ {0}`, represented as
tuples `Fin n → Option (ZMod p)` with at least one `some` coordinate. -/
abbrev SignedPoset (p n : ℕ) : Type :=
  {x : Fin n → Option (ZMod p) // ∃ i : Fin n, (x i).isSome}

/-- The `ZMod p`-shift action on `ZMod.SignedPoset p n`. -/
def signedPosetShift {p n : ℕ} (g : ZMod p) (x : SignedPoset p n) : SignedPoset p n :=
  ⟨signedShift g x.val, let ⟨i, hi⟩ := x.property; ⟨i, (isSome_signedShift g x.val i).symm ▸ hi⟩⟩

/-- Unfolding equation for `ZMod.signedPosetShift`. -/
lemma signedPosetShift_def {p n : ℕ} (g : ZMod p) (x : SignedPoset p n) :
    signedPosetShift g x =
      ⟨signedShift g x.val, let ⟨i, hi⟩ :=
          x.property; ⟨i, (isSome_signedShift g x.val i).symm ▸ hi⟩⟩ :=
  rfl

@[simp, grind =]
lemma coe_signedPosetShift {p n : ℕ} (g : ZMod p) (x : SignedPoset p n) :
    (signedPosetShift g x).val = signedShift g x.val :=
  rfl

@[simp]
lemma signedPosetShift_zero {p n : ℕ} (x : SignedPoset p n) :
    signedPosetShift 0 x = x := by
  ext1; exact signedShift_zero x.val

/-- Additive action law for `ZMod.signedPosetShift`. -/
lemma signedPosetShift_add {p n : ℕ} (g h : ZMod p) (x : SignedPoset p n) :
    signedPosetShift (g + h) x = signedPosetShift g (signedPosetShift h x) := by
  ext1; exact signedShift_add g h x.val

end SignedVectors

end ZMod

/-! ### Private Alternating Target Complex and Smith `(τ, σ)` Obstruction -/

section TargetAndSmith

private noncomputable def joinToSignedPoset {p n : ℕ} (S : ZMod.JoinPoset p n) :
    ZMod.SignedPoset p n := by
  classical
  refine ⟨fun i ↦ if h : ∃ a : ZMod p, (i, a) ∈ S.val then some h.choose else none, ?_⟩
  rcases S.property.1 with ⟨⟨i₀, a₀⟩, hmem⟩
  exact ⟨i₀, by simp [show ∃ a : ZMod p, (i₀, a) ∈ S.val from ⟨a₀, hmem⟩]⟩

private lemma joinToSignedPoset_eq_some_iff {p n : ℕ} (S : ZMod.JoinPoset p n)
    (i : Fin n) (a : ZMod p) :
    (joinToSignedPoset S).val i = some a ↔ (i, a) ∈ S.val := by
  classical
  simp only [joinToSignedPoset]
  split_ifs with hex
  · simp only [Option.some.injEq]
    exact ⟨fun h ↦ h ▸ hex.choose_spec,
      fun hmem ↦ S.property.2 (i, hex.choose) hex.choose_spec (i, a) hmem rfl⟩
  · simp only [false_iff]; exact fun hmem ↦ hex ⟨a, hmem⟩

private lemma signedLe_joinToSignedPoset_of_subset {p n : ℕ} {S₁ S₂ : ZMod.JoinPoset p n}
    (hsub : S₁.val ⊆ S₂.val) :
    ZMod.SignedLe (joinToSignedPoset S₁).val (joinToSignedPoset S₂).val := fun i a h₁ ↦ by
  rw [joinToSignedPoset_eq_some_iff] at h₁ ⊢; exact hsub h₁

private lemma joinToSignedPoset_shiftJoinPoset {p n : ℕ} (g : ZMod p) (S : ZMod.JoinPoset p n) :
    joinToSignedPoset (ZMod.shiftJoinPoset g S) =
      ZMod.signedPosetShift g (joinToSignedPoset S) := by
  ext1; funext i
  cases h : (ZMod.signedPosetShift g (joinToSignedPoset S)).val i with
  | none =>
    cases h' : (joinToSignedPoset (ZMod.shiftJoinPoset g S)).val i with
    | none => rfl
    | some b =>
      rw [joinToSignedPoset_eq_some_iff, ZMod.mem_shiftJoinPoset_iff] at h'
      have hsome : (joinToSignedPoset S).val i = some (b - g) :=
        (joinToSignedPoset_eq_some_iff S i (b - g)).mpr h'
      simp [hsome] at h
  | some b =>
    simp only [ZMod.coe_signedPosetShift, ZMod.signedShift_apply, Option.map_eq_some_iff] at h
    rcases h with ⟨a, ha, rfl⟩
    rw [joinToSignedPoset_eq_some_iff] at ha ⊢
    rw [ZMod.mem_shiftJoinPoset_iff, add_sub_cancel_left]
    exact ha

private abbrev VL (p M : ℕ) : Type := ZMod p × Fin M

private def vlKey {p M : ℕ} [NeZero p] (y : VL p M) : Fin p ×ₗ Fin M :=
  toLex (⟨y.1.val, y.1.val_lt⟩, y.2)

private lemma vlKey_injective {p M : ℕ} [NeZero p] :
    Function.Injective (vlKey (p := p) (M := M)) := by
  rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ h
  have h' : ((⟨a₁.val, a₁.val_lt⟩ : Fin p), j₁) = ((⟨a₂.val, a₂.val_lt⟩ : Fin p), j₂) :=
    ofLex.injective h
  exact Prod.ext (ZMod.val_injective p (congrArg Fin.val (Prod.mk.inj h').1)) (Prod.mk.inj h').2

private def shiftVL {p M : ℕ} (g : ZMod p) (y : VL p M) : VL p M := (g + y.1, y.2)

private lemma shiftVL_injective {p M : ℕ} (g : ZMod p) :
    Function.Injective (shiftVL (p := p) (M := M) g) := by
  rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ h
  rcases Prod.mk.inj h with ⟨h1, h2⟩
  exact Prod.ext (add_left_cancel h1) h2

private def IsTargetSimplex {p M : ℕ} (α : Fin M → ℕ) (T : Finset (VL p M)) : Prop :=
  ∀ j : Fin M, (T.filter (fun y ↦ y.2 = j)).card ≤ α j

private lemma isTargetSimplex_subset {p M : ℕ} {α : Fin M → ℕ} {T₁ T₂ : Finset (VL p M)}
    (hsub : T₁ ⊆ T₂) (hT₂ : IsTargetSimplex α T₂) : IsTargetSimplex α T₁ :=
  fun j ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hT₂ j)

private lemma card_le_sum_of_isTargetSimplex {p M : ℕ} {α : Fin M → ℕ} {T : Finset (VL p M)}
    (hT : IsTargetSimplex α T) : T.card ≤ ∑ j : Fin M, α j := by
  classical
  have hpart : T = Finset.univ.biUnion (fun j : Fin M ↦ T.filter (fun y ↦ y.2 = j)) := by
    ext y; simp
  calc
    T.card = (Finset.univ.biUnion (fun j : Fin M ↦ T.filter (fun y ↦ y.2 = j))).card := by
      rw [← hpart]
    _ ≤ ∑ j : Fin M, (T.filter (fun y ↦ y.2 = j)).card := Finset.card_biUnion_le
    _ ≤ ∑ j : Fin M, α j := Finset.sum_le_sum fun j _ ↦ hT j

private lemma isTargetSimplex_shift {p M : ℕ} {α : Fin M → ℕ} (g : ZMod p)
    {T : Finset (VL p M)} (hT : IsTargetSimplex α T) :
    IsTargetSimplex α (T.image (shiftVL g)) := by
  classical
  intro j
  have himg : (T.image (shiftVL g)).filter (fun y ↦ y.2 = j) =
      (T.filter (fun y ↦ y.2 = j)).image (shiftVL g) := by
    ext ⟨a, j'⟩; simp only [Finset.mem_filter, Finset.mem_image, shiftVL]
    constructor
    · rintro ⟨⟨⟨b, jb⟩, hb, heq⟩, rfl⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨(b, jb), ⟨hb, rfl⟩, rfl⟩
    · rintro ⟨⟨b, jb⟩, ⟨hb, rfl⟩, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨⟨(b, jb), hb, rfl⟩, rfl⟩
  rw [himg]; exact Finset.card_image_le.trans (hT j)

private lemma no_fixed_point_target {p M : ℕ} [Fact p.Prime] {α : Fin M → ℕ}
    (hα_lt : ∀ j : Fin M, α j ≤ p - 1) {T : Finset (VL p M)} (hTne : T.Nonempty)
    (hT : IsTargetSimplex α T) {g : ZMod p} (hg : g ≠ 0) :
    T.image (shiftVL g) ≠ T := by
  classical
  intro hfix
  rcases hTne with ⟨⟨a₀, j₀⟩, ha₀⟩
  have hstep : ∀ m : ℕ, (a₀ + (m : ZMod p) * g, j₀) ∈ T := by
    intro m; induction m with
    | zero => simpa using ha₀
    | succ m ih =>
      have him := Finset.mem_image_of_mem (shiftVL g) ih; rw [hfix] at him
      simpa [shiftVL, Nat.cast_succ, add_mul, one_mul, add_assoc, add_comm g] using him
  have hall : ∀ r : ZMod p, (a₀ + r * g, j₀) ∈ T := fun r ↦ by
    simpa [ZMod.natCast_zmod_val] using hstep r.val
  have hcard : p ≤ (T.filter (fun y ↦ y.2 = j₀)).card := by
    let f : ZMod p → VL p M := fun r ↦ (a₀ + r * g, j₀)
    have hinj : Function.Injective f := fun r₁ r₂ heq ↦
      mul_right_cancel₀ hg (add_left_cancel (congrArg Prod.fst heq))
    have hsub : Finset.univ.image f ⊆ T.filter (fun y ↦ y.2 = j₀) := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨hall r, rfl⟩
    have hcard_f : (Finset.univ.image f).card = p := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
    exact hcard_f.symm.le.trans (Finset.card_le_card hsub)
  have hp_pos : 0 < p := Fact.out (p := Nat.Prime p) |>.pos
  have hle := (hcard.trans (hT j₀)).trans (hα_lt j₀)
  omega

private def OrderedTargetPred (p M : ℕ) [NeZero p] (α : Fin M → ℕ) (k : ℕ)
    (u : Fin (k + 1) → VL p M) : Prop :=
  StrictMono (vlKey ∘ u) ∧ IsTargetSimplex α (Finset.univ.image u)

private lemma orderedTargetPred_face {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ}
    (r : Fin (k + 2)) {u : Fin (k + 2) → VL p M} (hu : OrderedTargetPred p M α (k + 1) u) :
    OrderedTargetPred p M α k (u ∘ r.succAbove) := by
  classical
  refine ⟨hu.1.comp (Fin.strictMono_succAbove r), isTargetSimplex_subset ?_ hu.2⟩
  intro y hy; rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
  exact Finset.mem_image_of_mem u (Finset.mem_univ (r.succAbove a))

private abbrev OrderedTargetSimplex (p M : ℕ) [NeZero p] (α : Fin M → ℕ) (k : ℕ) : Type :=
  ZMod.SimpTuple (OrderedTargetPred p M α) k

private abbrev ChainL (p M : ℕ) [NeZero p] (α : Fin M → ℕ) (k : ℕ) : Type :=
  ZMod.SimpChain p (OrderedTargetPred p M α) k

private noncomputable def bdryL {p M : ℕ} [NeZero p] (α : Fin M → ℕ) (k : ℕ) :
    ChainL p M α (k + 1) →ₗ[ZMod p] ChainL p M α k :=
  ZMod.simpBdry p orderedTargetPred_face k

private lemma bdryL_single {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ}
    (u : OrderedTargetSimplex p M α (k + 1)) (c : ZMod p) :
    bdryL α k (Finsupp.single u c) =
      c • ∑ r : Fin (k + 2), (-1 : ZMod p) ^ (r : ℕ) •
        Finsupp.single (ZMod.simpFace orderedTargetPred_face r u) 1 :=
  ZMod.simpBdry_single orderedTargetPred_face u c

private noncomputable def augL {p M : ℕ} [NeZero p] (α : Fin M → ℕ) :
    ChainL p M α 0 →ₗ[ZMod p] ZMod p :=
  ZMod.simpAug p (OrderedTargetPred p M α)

private lemma augL_single {p M : ℕ} [NeZero p] {α : Fin M → ℕ}
    (u : OrderedTargetSimplex p M α 0) (c : ZMod p) :
    augL α (Finsupp.single u c) = c :=
  ZMod.simpAug_single u c

private lemma sortedTargetSimplex_pred {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ}
    {f : Fin (k + 1) → VL p M} (hinj : Function.Injective f)
    (hf : IsTargetSimplex α (Finset.univ.image f)) :
    OrderedTargetPred p M α k (f ∘ Tuple.sort (vlKey ∘ f)) := by
  classical
  let σ := Tuple.sort (vlKey ∘ f)
  refine ⟨fun a b hab ↦ lt_of_le_of_ne (Tuple.monotone_sort (vlKey ∘ f) hab.le)
    fun heq ↦ hab.ne (σ.injective (hinj (vlKey_injective heq))), ?_⟩
  have himg : Finset.univ.image (f ∘ σ) = Finset.univ.image f := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨σ a, ha⟩, fun ⟨b, hb⟩ ↦ ⟨σ.symm b, by simpa using hb⟩⟩
  exact himg ▸ hf

private def sortedTargetSimplex {p M : ℕ} [NeZero p] (α : Fin M → ℕ) {k : ℕ}
    (f : Fin (k + 1) → VL p M) (hinj : Function.Injective f)
    (hf : IsTargetSimplex α (Finset.univ.image f)) : OrderedTargetSimplex p M α k :=
  ⟨f ∘ Tuple.sort (vlKey ∘ f), sortedTargetSimplex_pred hinj hf⟩

private noncomputable def altTerm {p M : ℕ} [NeZero p] (α : Fin M → ℕ) {k : ℕ}
    (f : Fin (k + 1) → VL p M) (hf : IsTargetSimplex α (Finset.univ.image f)) :
    ChainL p M α k := by
  classical
  exact if hinj : Function.Injective f then
    ((Tuple.sort (vlKey ∘ f)).sign : ZMod p) •
      Finsupp.single (sortedTargetSimplex α f hinj hf) (1 : ZMod p)
  else 0

private lemma sign_sq_zmod (p : ℕ) {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (π.sign : ZMod p) * (π.sign : ZMod p) = 1 := by
  have hz : (π.sign : ℤ) * (π.sign : ℤ) = 1 := by
    have := congrArg Units.val (Int.units_mul_self π.sign)
    simp only [Units.val_mul, Units.val_one] at this; exact this
  rw [← Int.cast_mul, hz, Int.cast_one]

private lemma altTerm_comp_perm {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ}
    (π : Equiv.Perm (Fin (k + 1))) (f : Fin (k + 1) → VL p M)
    (hf : IsTargetSimplex α (Finset.univ.image f)) :
    altTerm α (f ∘ π) (by
      have himg : Finset.univ.image (f ∘ π) = Finset.univ.image f := by
        ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨a, ha⟩ ↦ ⟨π a, ha⟩, fun ⟨b, hb⟩ ↦ ⟨π.symm b, by simpa using hb⟩⟩
      exact himg ▸ hf) = (π.sign : ZMod p) • altTerm α f hf := by
  classical
  by_cases hinj : Function.Injective f
  · have hinj' : Function.Injective (f ∘ π) := hinj.comp π.injective
    let σ₁ := Tuple.sort (vlKey ∘ f)
    let σ₂ := Tuple.sort (vlKey ∘ (f ∘ π))
    have hcomp_key := Tuple.comp_perm_comp_sort_eq_comp_sort (f := vlKey ∘ f) (σ := π)
    have hperm_eq : π * σ₂ = σ₁ := by
      ext r
      have hr : π (σ₂ r) = σ₁ r := hinj (vlKey_injective (congrFun hcomp_key r))
      exact congrArg Fin.val hr
    have hσ₂ : σ₂ = π⁻¹ * σ₁ := eq_inv_mul_of_mul_eq hperm_eq
    have hcomp : (f ∘ π) ∘ σ₂ = f ∘ σ₁ := funext fun r ↦
      congrArg f (congrFun (congrArg DFunLike.coe hperm_eq) r)
    rw [altTerm, dite_eq_left hinj', altTerm, dite_eq_left hinj, smul_smul]
    have hsign_eq : (σ₂.sign : ZMod p) = (π.sign : ZMod p) * (σ₁.sign : ZMod p) := by
      rw [hσ₂, map_mul, Equiv.Perm.sign_inv]; push_cast; rfl
    rw [hsign_eq]; congr 2; exact Subtype.ext hcomp
  · have hinj' : ¬ Function.Injective (f ∘ π) := fun h ↦
      hinj fun a b hab ↦ π.symm.injective (h (by simp [hab]))
    rw [altTerm, dite_eq_right hinj', altTerm, dite_eq_right hinj, smul_zero]

private lemma altTerm_strictMono {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ}
    (u : OrderedTargetSimplex p M α k) : altTerm α u.val u.property.2 = Finsupp.single u 1 := by
  classical
  have hinj : Function.Injective u.val := fun a b h ↦ u.property.1.injective (congrArg vlKey h)
  have hsort : Tuple.sort (vlKey ∘ u.val) = 1 :=
    Tuple.sort_eq_refl_iff_monotone.mpr u.property.1.monotone
  rw [altTerm, dite_eq_left hinj]
  have hs1 : ((Tuple.sort (vlKey ∘ u.val)).sign : ZMod p) = 1 := by rw [hsort]; simp
  rw [hs1, one_smul]
  congr 1; exact Subtype.ext (funext fun r ↦ by simp [sortedTargetSimplex, hsort])

private lemma bdryL_altTerm {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ}
    (f : Fin (k + 2) → VL p M) (hf : IsTargetSimplex α (Finset.univ.image f)) :
    bdryL α k (altTerm α f hf) =
      ∑ r : Fin (k + 2), (-1 : ZMod p) ^ (r : ℕ) •
        altTerm α (f ∘ r.succAbove) (isTargetSimplex_subset (by
          intro y hy; rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
          exact Finset.mem_image_of_mem f (Finset.mem_univ _)) hf) := by
  classical
  have hface_sub (g : Fin (k + 2) → VL p M) (hg : IsTargetSimplex α (Finset.univ.image g))
      (r : Fin (k + 2)) : IsTargetSimplex α (Finset.univ.image (g ∘ r.succAbove)) :=
    isTargetSimplex_subset (by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
      exact Finset.mem_image_of_mem g (Finset.mem_univ _)) hg
  by_cases hinj : Function.Injective f
  · let σ := Tuple.sort (vlKey ∘ f)
    let u₀ : OrderedTargetSimplex p M α (k + 1) := sortedTargetSimplex α f hinj hf
    have halt_f : altTerm α f hf = (σ.sign : ZMod p) • Finsupp.single u₀ 1 := dite_eq_left hinj
    rw [halt_f, map_smul, bdryL_single, one_smul, Finset.smul_sum]
    conv_rhs => rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h_compl : ∀ m : Fin (k + 1), σ (r.succAbove m) ≠ σ r := fun m h ↦
      (Fin.succAbove_ne r m) (σ.injective h)
    choose πf hπf using fun m : Fin (k + 1) ↦ Fin.exists_succAbove_eq (h_compl m)
    have hπ_inj : Function.Injective πf := fun m₁ m₂ hm ↦
      Fin.succAbove_right_injective (σ.injective
        ((hπf m₁).symm.trans ((congrArg (σ r).succAbove hm).trans (hπf m₂))))
    let π : Equiv.Perm (Fin (k + 1)) := Equiv.ofBijective πf
      (Finite.injective_iff_bijective.mp hπ_inj)
    have hcomp_π : (f ∘ (σ r).succAbove) ∘ π = u₀.val ∘ r.succAbove :=
      funext fun m ↦ congrArg f (hπf m)
    have hsign_π : (π.sign : ZMod p) * (-1 : ZMod p) ^ (σ r : ℕ) =
        (σ.sign : ZMod p) * (-1 : ZMod p) ^ (r : ℕ) := by
      let δ₁ := Equiv.Perm.decomposeFin'Symm (σ r) π
      let δ₂ := Equiv.Perm.decomposeFin'Symm r (1 : Equiv.Perm (Fin (k + 1)))
      have hδ : δ₁ = σ * δ₂ := by
        ext m; simp only [δ₁, δ₂, Equiv.Perm.decomposeFin'Symm, Equiv.ofBijective_apply,
          Equiv.Perm.mul_apply]
        induction m using Fin.cases with
        | zero => simp
        | succ m₀ => simp [π, hπf m₀]
      have hs1 : (δ₁.sign : ZMod p) = (-1 : ZMod p) ^ (σ r : ℕ) * (π.sign : ZMod p) := by
        rw [show (δ₁.sign : ZMod p) = ((Equiv.Perm.decomposeFin'Symm (σ r) π).sign : ZMod p)
          from rfl, Equiv.Perm.sign_decomposeFin'Symm]; push_cast; rfl
      have hs2 : (δ₂.sign : ZMod p) = (-1 : ZMod p) ^ (r : ℕ) := by
        rw [show (δ₂.sign : ZMod p) = ((Equiv.Perm.decomposeFin'Symm r 1).sign : ZMod p)
          from rfl, Equiv.Perm.sign_decomposeFin'Symm]; push_cast; simp
      have hmul_s : (δ₁.sign : ZMod p) = (σ.sign : ZMod p) * (δ₂.sign : ZMod p) := by
        rw [hδ, Equiv.Perm.sign_mul]; push_cast; rfl
      rw [hs1, hs2] at hmul_s
      rw [mul_comm]; exact hmul_s
    have halt_face : altTerm α (f ∘ (σ r).succAbove) (hface_sub f hf (σ r)) =
        (π.sign : ZMod p) • Finsupp.single (ZMod.simpFace orderedTargetPred_face r u₀) 1 := by
      have h1 := altTerm_comp_perm π (f ∘ (σ r).succAbove) (hface_sub f hf (σ r))
      have h2 := altTerm_strictMono (ZMod.simpFace orderedTargetPred_face r u₀)
      have heq_alt : altTerm α ((f ∘ (σ r).succAbove) ∘ π) (by
          have himg : Finset.univ.image ((f ∘ (σ r).succAbove) ∘ π) =
              Finset.univ.image (f ∘ (σ r).succAbove) := by
            ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
            exact ⟨fun ⟨a, ha⟩ ↦ ⟨π a, ha⟩, fun ⟨b, hb⟩ ↦ ⟨π.symm b, by simpa using hb⟩⟩
          exact himg ▸ hface_sub f hf (σ r)) =
          altTerm α (ZMod.simpFace orderedTargetPred_face r u₀).val
            (ZMod.simpFace orderedTargetPred_face r u₀).property.2 := by congr 1
      rw [heq_alt, h2] at h1
      calc
        altTerm α (f ∘ (σ r).succAbove) (hface_sub f hf (σ r))
          = ((π.sign : ZMod p) * (π.sign : ZMod p)) •
              altTerm α (f ∘ (σ r).succAbove) (hface_sub f hf (σ r)) := by
              rw [sign_sq_zmod, one_smul]
        _ = (π.sign : ZMod p) • Finsupp.single (ZMod.simpFace orderedTargetPred_face r u₀) 1 := by
              rw [← smul_smul, ← h1]
    rw [halt_face, smul_smul, smul_smul, mul_comm ((-1 : ZMod p) ^ (σ r : ℕ)), hsign_π]
  · rw [altTerm, dite_eq_right hinj, map_zero]; symm
    simp only [Function.Injective, not_forall] at hinj
    rcases hinj with ⟨a, b, hab, hne⟩
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
    have hdisj : Disjoint {a, b}
        (Finset.univ.filter (fun r : Fin (k + 2) ↦ r ≠ a ∧ r ≠ b)) := by
      rw [Finset.disjoint_left]; intro r hr hrf
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and] at hr hrf; rcases hr with rfl | rfl <;> tauto
    have hunion : ({a, b} : Finset (Fin (k + 2))) ∪
        Finset.univ.filter (fun r : Fin (k + 2) ↦ r ≠ a ∧ r ≠ b) = Finset.univ := by
      ext r; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases ha : r = a <;> by_cases hb : r = b <;> tauto
    have hsplit : ∑ r : Fin (k + 2),
          (-1 : ZMod p) ^ (r : ℕ) • altTerm α (f ∘ r.succAbove) (hface_sub f hf r) =
        ((-1 : ZMod p) ^ (a : ℕ) • altTerm α (f ∘ a.succAbove) (hface_sub f hf a) +
          (-1 : ZMod p) ^ (b : ℕ) • altTerm α (f ∘ b.succAbove) (hface_sub f hf b)) +
        ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ r ≠ a ∧ r ≠ b),
          (-1 : ZMod p) ^ (r : ℕ) • altTerm α (f ∘ r.succAbove) (hface_sub f hf r) := by
      conv_lhs => rw [← hunion]
      rw [Finset.sum_union hdisj, Finset.sum_pair hlt.ne]
    rw [hsplit]
    have hrest : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ r ≠ a ∧ r ≠ b),
        (-1 : ZMod p) ^ (r : ℕ) • altTerm α (f ∘ r.succAbove) (hface_sub f hf r) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rcases Fin.exists_succAbove_eq hr.1.symm with ⟨a', ha'⟩
      rcases Fin.exists_succAbove_eq hr.2.symm with ⟨b', hb'⟩
      have hne' : a' ≠ b' := fun heq ↦ hne (ha'.symm.trans ((congrArg r.succAbove heq).trans hb'))
      have hninj' : ¬ Function.Injective (f ∘ r.succAbove) := fun h ↦
        hne' (h (by simp [Function.comp_apply, ha', hb', hab]))
      rw [altTerm, dite_eq_right hninj', smul_zero]
    rw [hrest, add_zero]
    let a' : Fin (k + 1) := ⟨a.val, by omega⟩
    let b' : Fin (k + 1) := ⟨b.val - 1, by omega⟩
    have ha'b' : a' ≤ b' := by rw [Fin.le_iff_val_le_val]; dsimp [a', b']; omega
    let σ : Equiv.Perm (Fin (k + 1)) := Fin.cycleIcc a' b'
    have hface : f ∘ a.succAbove = (f ∘ b.succAbove) ∘ σ := by
      funext m; simp only [Function.comp_apply]
      rcases lt_or_ge m a' with hma | hma
      · have hm1 : m.castSucc < a := by rw [Fin.lt_def]; exact hma
        rw [Fin.cycleIcc_of_lt hma, Fin.succAbove_of_castSucc_lt _ _ hm1,
          Fin.succAbove_of_castSucc_lt _ _ (lt_trans hm1 hlt)]
      · rcases lt_trichotomy m b' with hmb | rfl | hmb
        · have hle1 : a ≤ m.castSucc := by rw [Fin.le_iff_val_le_val]; exact hma
          have hm1 : (m + 1).castSucc < b := by
            have hm1v : (m + 1 : Fin (k + 1)).val = m.val + 1 :=
              Fin.val_add_one_of_lt (lt_of_lt_of_le hmb (Fin.le_last _))
            rw [Fin.lt_def] at hmb ⊢; dsimp [b'] at hmb; rw [Fin.val_castSucc, hm1v]; omega
          rw [Fin.cycleIcc_of_ge_of_lt hma hmb, Fin.succAbove_of_le_castSucc _ _ hle1,
            Fin.succAbove_of_castSucc_lt _ _ hm1]
          exact congrArg f (Fin.ext (by
            have : (m + 1 : Fin (k + 1)).val = m.val + 1 :=
              Fin.val_add_one_of_lt (lt_of_lt_of_le hmb (Fin.le_last _))
            simp [this]))
        · have hle_a : a ≤ b'.castSucc := by rw [Fin.le_iff_val_le_val]; dsimp [b']; omega
          have ha_lt_b : a'.castSucc < b := by rw [Fin.lt_def]; exact hlt
          rw [Fin.cycleIcc_of_last ha'b', Fin.succAbove_of_le_castSucc _ _ hle_a,
            Fin.succAbove_of_castSucc_lt _ _ ha_lt_b]
          exact (congrArg f (Fin.ext (by simp [b']; omega))).trans
            (hab.symm.trans (congrArg f (Fin.ext (by simp [a']))))
        · have hle_a : a ≤ m.castSucc := by
            rw [Fin.le_iff_val_le_val, Fin.val_castSucc]; rw [Fin.le_iff_val_le_val] at hma
            dsimp [a'] at hma; omega
          have hle_b : b ≤ m.castSucc := by
            rw [Fin.le_iff_val_le_val, Fin.val_castSucc]; rw [Fin.lt_def] at hmb
            dsimp [b'] at hmb; omega
          rw [Fin.cycleIcc_of_gt hmb, Fin.succAbove_of_le_castSucc _ _ hle_a,
            Fin.succAbove_of_le_castSucc _ _ hle_b]
    have halt_eq : altTerm α (f ∘ a.succAbove) (hface_sub f hf a) =
        (σ.sign : ZMod p) • altTerm α (f ∘ b.succAbove) (hface_sub f hf b) := by
      have h1 := altTerm_comp_perm σ (f ∘ b.succAbove) (hface_sub f hf b)
      exact (show altTerm α (f ∘ a.succAbove) _ = altTerm α ((f ∘ b.succAbove) ∘ σ) _ by
        congr 1).trans h1
    have hpow : (-1 : ZMod p) ^ (a : ℕ) * (σ.sign : ZMod p) + (-1 : ZMod p) ^ (b : ℕ) = 0 := by
      have hsign : (σ.sign : ZMod p) = (-1 : ZMod p) ^ ((b : ℕ) - (a : ℕ) - 1) := by
        rw [show (σ.sign : ZMod p) = ((Fin.cycleIcc a' b').sign : ZMod p) from rfl,
          Fin.sign_cycleIcc_of_le ha'b']
        push_cast; congr 1; simp [a', b']; omega
      rw [hsign, ← pow_add, show (a : ℕ) + ((b : ℕ) - (a : ℕ) - 1) = (b : ℕ) - 1 by omega]
      obtain ⟨m, hm⟩ : ∃ m, (b : ℕ) = m + 1 := ⟨b.val - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel, pow_succ]; ring
    rw [halt_eq, smul_smul, ← add_smul, hpow, zero_smul]

private noncomputable def shiftL {p M : ℕ} [NeZero p] (α : Fin M → ℕ) (g : ZMod p) (k : ℕ) :
    ChainL p M α k →ₗ[ZMod p] ChainL p M α k :=
  Finsupp.linearCombination (ZMod p) fun u ↦
    altTerm α (shiftVL g ∘ u.val) (by
      have himg : Finset.univ.image (shiftVL g ∘ u.val) =
          (Finset.univ.image u.val).image (shiftVL g) := by ext y; simp [Finset.mem_image]
      exact himg ▸ isTargetSimplex_shift g u.property.2)

private lemma shiftL_single {p M : ℕ} [NeZero p] {α : Fin M → ℕ} (g : ZMod p) {k : ℕ}
    (u : OrderedTargetSimplex p M α k) (c : ZMod p) :
    shiftL α g k (Finsupp.single u c) =
      c • altTerm α (shiftVL g ∘ u.val) (by
        have himg : Finset.univ.image (shiftVL g ∘ u.val) =
            (Finset.univ.image u.val).image (shiftVL g) := by ext y; simp [Finset.mem_image]
        exact himg ▸ isTargetSimplex_shift g u.property.2) := by
  simp [shiftL]

private lemma shiftL_altTerm {p M : ℕ} [NeZero p] {α : Fin M → ℕ} (g : ZMod p) {k : ℕ}
    (f : Fin (k + 1) → VL p M) (hf : IsTargetSimplex α (Finset.univ.image f)) :
    shiftL α g k (altTerm α f hf) =
      altTerm α (shiftVL g ∘ f) (by
        have himg : Finset.univ.image (shiftVL g ∘ f) =
            (Finset.univ.image f).image (shiftVL g) := by ext y; simp [Finset.mem_image]
        exact himg ▸ isTargetSimplex_shift g hf) := by
  classical
  by_cases hinj : Function.Injective f
  · let σ := Tuple.sort (vlKey ∘ f)
    have h1 := altTerm_comp_perm σ (shiftVL g ∘ f) (by
      have himg : Finset.univ.image (shiftVL g ∘ f) =
          (Finset.univ.image f).image (shiftVL g) := by ext y; simp [Finset.mem_image]
      exact himg ▸ isTargetSimplex_shift g hf)
    rw [altTerm, dite_eq_left hinj, map_smul, shiftL_single, one_smul]
    change (σ.sign : ZMod p) • altTerm α ((shiftVL g ∘ f) ∘ σ) _ = _
    rw [h1, smul_smul, sign_sq_zmod, one_smul]
  · have hinj' : ¬ Function.Injective (shiftVL g ∘ f) := fun h ↦
      hinj ((shiftVL_injective g).of_comp_iff f |>.mp h)
    rw [altTerm, dite_eq_right hinj, map_zero, altTerm, dite_eq_right hinj']

private lemma shiftL_zero {p M : ℕ} [NeZero p] (α : Fin M → ℕ) (k : ℕ) (x : ChainL p M α k) :
    shiftL α 0 k x = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | single u c =>
    have h0 : shiftVL (0 : ZMod p) ∘ u.val = u.val := funext fun r ↦ Prod.ext (zero_add _) rfl
    rw [shiftL_single]
    rw [show altTerm α (shiftVL (0 : ZMod p) ∘ u.val) _ = altTerm α u.val u.property.2 by congr 1,
      altTerm_strictMono, Finsupp.smul_single_one]

private lemma shiftL_add {p M : ℕ} [NeZero p] (α : Fin M → ℕ) (g h : ZMod p) (k : ℕ)
    (x : ChainL p M α k) : shiftL α (g + h) k x = shiftL α g k (shiftL α h k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | single u c =>
    rw [shiftL_single, shiftL_single, map_smul, shiftL_altTerm]
    congr 1
    exact (show altTerm α (shiftVL (g + h) ∘ u.val) _ =
      altTerm α (shiftVL g ∘ shiftVL h ∘ u.val) _ by
      congr 1; funext r; simp [shiftVL, add_assoc])

private lemma bdryL_shiftL {p M : ℕ} [NeZero p] (α : Fin M → ℕ) (g : ZMod p) (k : ℕ)
    (x : ChainL p M α (k + 1)) : bdryL α k (shiftL α g (k + 1) x) = shiftL α g k (bdryL α k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | single u c =>
    rw [shiftL_single, bdryL_single, map_smul, map_smul, map_sum, bdryL_altTerm]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, shiftL_single, one_smul]; rfl

private lemma augL_altTerm_zero {p M : ℕ} [NeZero p] {α : Fin M → ℕ}
    (f : Fin 1 → VL p M) (hf : IsTargetSimplex α (Finset.univ.image f)) :
    augL α (altTerm α f hf) = 1 := by
  classical
  have hinj : Function.Injective f := fun a b _ ↦ Fin.eq_zero a ▸ Fin.eq_zero b ▸ rfl
  have hsort : Tuple.sort (vlKey ∘ f) = 1 := by
    ext r; fin_cases r; exact congrArg Fin.val (Fin.eq_zero _)
  rw [altTerm, dite_eq_left hinj, map_smul, augL_single]
  have hs1 : ((Tuple.sort (vlKey ∘ f)).sign : ZMod p) = 1 := by rw [hsort]; simp
  simp [hs1]

private lemma augL_shiftL {p M : ℕ} [NeZero p] (α : Fin M → ℕ) (g : ZMod p)
    (x : ChainL p M α 0) : augL α (shiftL α g 0 x) = augL α x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | single u c =>
    rw [shiftL_single, map_smul, augL_altTerm_zero, augL_single, smul_eq_mul, mul_one]

private noncomputable def tauL {p M : ℕ} [NeZero p] (α : Fin M → ℕ) (k : ℕ) :
    ChainL p M α k →ₗ[ZMod p] ChainL p M α k := LinearMap.id - shiftL α 1 k

private noncomputable def sigL {p M : ℕ} [NeZero p] (α : Fin M → ℕ) (k : ℕ) :
    ChainL p M α k →ₗ[ZMod p] ChainL p M α k := ∑ g : ZMod p, shiftL α g k

private lemma bdryL_tauL {p M : ℕ} [NeZero p] (α : Fin M → ℕ) (k : ℕ)
    (x : ChainL p M α (k + 1)) : bdryL α k (tauL α (k + 1) x) = tauL α k (bdryL α k x) := by
  simp [tauL, map_sub, bdryL_shiftL]

private lemma bdryL_sigL {p M : ℕ} [NeZero p] (α : Fin M → ℕ) (k : ℕ)
    (x : ChainL p M α (k + 1)) : bdryL α k (sigL α (k + 1) x) = sigL α k (bdryL α k x) := by
  simp [sigL, map_sum, bdryL_shiftL]

private lemma augL_tauL {p M : ℕ} [NeZero p] (α : Fin M → ℕ) (x : ChainL p M α 0) :
    augL α (tauL α 0 x) = 0 := by
  simp [tauL, map_sub, augL_shiftL]

private def orbSimplex {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ} (g : ZMod p)
    (u : OrderedTargetSimplex p M α k) : OrderedTargetSimplex p M α k :=
  sortedTargetSimplex α (shiftVL g ∘ u.val)
    ((shiftVL_injective g).comp fun _ _ hab ↦ u.property.1.injective (congrArg vlKey hab))
    (by
      have himg : Finset.univ.image (shiftVL g ∘ u.val) =
          (Finset.univ.image u.val).image (shiftVL g) := by ext y; simp [Finset.mem_image]
      exact himg ▸ isTargetSimplex_shift g u.property.2)

private def orbSign {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ} (g : ZMod p)
    (u : OrderedTargetSimplex p M α k) : ZMod p := by
  classical
  exact ((Tuple.sort (vlKey ∘ (shiftVL g ∘ u.val))).sign : ZMod p)

private lemma orbSimplex_supp {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ} (g : ZMod p)
    (u : OrderedTargetSimplex p M α k) :
    Finset.univ.image (orbSimplex g u).val = (Finset.univ.image u.val).image (shiftVL g) := by
  classical
  ext y; simp only [orbSimplex, sortedTargetSimplex, Finset.mem_image, Finset.mem_univ, true_and,
    Function.comp_apply]
  let σ := Tuple.sort (vlKey ∘ (shiftVL g ∘ u.val))
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨u.val (σ a), ⟨σ a, rfl⟩, ha⟩,
    fun ⟨_, ⟨a, rfl⟩, ha⟩ ↦ ⟨σ.symm a, by rw [Equiv.apply_symm_apply]; exact ha⟩⟩

private lemma orderedTargetSimplex_ext_supp {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ}
    {u₁ u₂ : OrderedTargetSimplex p M α k}
    (heq : Finset.univ.image u₁.val = Finset.univ.image u₂.val) : u₁ = u₂ := by
  classical
  have himg : Finset.univ.image (vlKey ∘ u₁.val) = Finset.univ.image (vlKey ∘ u₂.val) := by
    simpa [Finset.image_image] using congrArg (Finset.image vlKey) heq
  have hfn : ∀ r : Fin (k + 1), vlKey (u₁.val r) = vlKey (u₂.val r) := by
    have hlt_cnt : ∀ (u : OrderedTargetSimplex p M α k) (r : Fin (k + 1)),
        ((Finset.univ.image (vlKey ∘ u.val)).filter (· < vlKey (u.val r))).card = r.val := by
      intro u r
      have hf : (Finset.univ.image (vlKey ∘ u.val)).filter (· < vlKey (u.val r)) =
          (Finset.univ.filter (· < r)).image (vlKey ∘ u.val) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Function.comp_apply]
        constructor
        · rintro ⟨⟨a, rfl⟩, hlt⟩; exact ⟨a, u.property.1.lt_iff_lt.mp hlt, rfl⟩
        · rintro ⟨a, hlt, rfl⟩; exact ⟨⟨a, rfl⟩, u.property.1 hlt⟩
      have hlt_fin : (Finset.univ.filter (· < r)).card = r.val := by
        have him : Finset.univ.filter (· < r) =
            (Finset.range r.val).attach.image fun m ↦
              (⟨m.val, lt_trans (Finset.mem_range.mp m.property) r.isLt⟩ : Fin (k + 1)) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun hlt ↦ ⟨a.val, hlt, Fin.ext rfl⟩,
            fun ⟨m, hm, hma⟩ ↦ by subst hma; exact hm⟩
        rw [him, Finset.card_image_of_injective _ fun _ _ h ↦ Subtype.ext (congrArg Fin.val h),
          Finset.card_attach, Finset.card_range]
      rw [hf, Finset.card_image_of_injective _ u.property.1.injective, hlt_fin]
    intro r
    have hmem1 : vlKey (u₁.val r) ∈ Finset.univ.image (vlKey ∘ u₂.val) :=
      himg ▸ Finset.mem_image_of_mem (vlKey ∘ u₁.val) (Finset.mem_univ r)
    rcases Finset.mem_image.mp hmem1 with ⟨s, _, hs⟩
    have hcs : s.val = r.val := by
      have h1 := hlt_cnt u₁ r
      have h2 := hlt_cnt u₂ s
      rw [himg, ← hs] at h1
      exact h2.symm.trans h1
    have hrs : s = r := Fin.ext hcs
    exact (hrs ▸ hs).symm
  exact Subtype.ext (funext fun r ↦ vlKey_injective (hfn r))

private lemma orbSimplex_zero {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ}
    (u : OrderedTargetSimplex p M α k) : orbSimplex 0 u = u :=
  orderedTargetSimplex_ext_supp (by rw [orbSimplex_supp]; ext ⟨a, j⟩; simp [shiftVL])

private lemma orbSimplex_add {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ}
    (g h : ZMod p) (u : OrderedTargetSimplex p M α k) :
    orbSimplex (g + h) u = orbSimplex g (orbSimplex h u) :=
  orderedTargetSimplex_ext_supp (by
    rw [orbSimplex_supp, orbSimplex_supp, orbSimplex_supp, Finset.image_image]
    ext ⟨a, j⟩; simp [shiftVL, add_assoc])

private lemma orbSimplex_free {p M : ℕ} [Fact p.Prime] {α : Fin M → ℕ}
    (hα_lt : ∀ j : Fin M, α j ≤ p - 1) {k : ℕ} {g₁ g₂ : ZMod p}
    (u : OrderedTargetSimplex p M α k) (heq : orbSimplex g₁ u = orbSimplex g₂ u) : g₁ = g₂ := by
  by_contra hne
  have hg : g₁ - g₂ ≠ 0 := sub_ne_zero.mpr hne
  have hfix : orbSimplex (g₁ - g₂) u = u := by
    have := congrArg (orbSimplex (-g₂)) heq
    rwa [← orbSimplex_add, ← orbSimplex_add, neg_add_cancel, orbSimplex_zero,
      add_comm (-g₂), ← sub_eq_add_neg] at this
  have hsupp := congrArg (fun w ↦ Finset.univ.image w.val) hfix
  rw [orbSimplex_supp] at hsupp
  exact no_fixed_point_target hα_lt ⟨u.val 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    u.property.2 hg hsupp

private lemma shiftL_single_eq {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ} (g : ZMod p)
    (u : OrderedTargetSimplex p M α k) (c : ZMod p) :
    shiftL α g k (Finsupp.single u c) = (c * orbSign g u) • Finsupp.single (orbSimplex g u) 1 := by
  classical
  have hinj : Function.Injective (shiftVL g ∘ u.val) :=
    (shiftVL_injective g).comp fun _ _ hab ↦ u.property.1.injective (congrArg vlKey hab)
  rw [shiftL_single, altTerm, dite_eq_left hinj, smul_smul]; rfl

private lemma orbSign_zero {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ}
    (u : OrderedTargetSimplex p M α k) : orbSign 0 u = 1 := by
  have h := shiftL_single_eq 0 u 1
  rw [shiftL_zero, one_mul, orbSimplex_zero] at h
  simpa using congrArg (fun z ↦ z u) h.symm

private lemma orbSign_add {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ}
    (g h : ZMod p) (u : OrderedTargetSimplex p M α k) :
    orbSign (g + h) u = orbSign h u * orbSign g (orbSimplex h u) := by
  have heq := shiftL_add α g h k (Finsupp.single u 1)
  rw [shiftL_single_eq, one_mul, shiftL_single_eq, one_mul, map_smul, shiftL_single_eq,
    one_mul, smul_smul, orbSimplex_add] at heq
  simpa using congrArg (fun z ↦ z (orbSimplex g (orbSimplex h u))) heq

private lemma orbSign_sq {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ} (g : ZMod p)
    (u : OrderedTargetSimplex p M α k) : orbSign g u * orbSign g u = 1 := by
  classical
  exact sign_sq_zmod p (Tuple.sort (vlKey ∘ (shiftVL g ∘ u.val)))

private lemma shiftL_apply_orb {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ} (g : ZMod p)
    (x : ChainL p M α k) (u : OrderedTargetSimplex p M α k) :
    shiftL α g k x u = orbSign (-g) u * x (orbSimplex (-g) u) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂, mul_add]
  | single v c =>
    rw [shiftL_single_eq]
    by_cases hv : orbSimplex g v = u
    · have hv' : v = orbSimplex (-g) u := by
        rw [← hv, ← orbSimplex_add, neg_add_cancel, orbSimplex_zero]
      subst hv
      have hs : orbSign (-g) (orbSimplex g v) = orbSign g v := by
        have h0 := orbSign_add (-g) g v
        rw [neg_add_cancel, orbSign_zero] at h0
        have := congrArg (orbSign g v * ·) h0
        simpa [← mul_assoc, orbSign_sq] using this.symm
      simp [hv'.symm, hs, mul_comm]
    · have hv' : v ≠ orbSimplex (-g) u := fun h ↦ hv (by
        rw [h, ← orbSimplex_add, add_neg_cancel, orbSimplex_zero])
      simp [Finsupp.single_eq_of_ne (Ne.symm hv), Finsupp.single_eq_of_ne (Ne.symm hv')]

private lemma orbSet_nonempty {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ}
    (u : OrderedTargetSimplex p M α k) :
    (Finset.univ.image (fun g : ZMod p ↦ orbSimplex g u)).Nonempty :=
  ⟨u, Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, orbSimplex_zero u⟩⟩

private noncomputable def orbRep {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ}
    (u : OrderedTargetSimplex p M α k) : OrderedTargetSimplex p M α k :=
  (orbSet_nonempty u).choose

private lemma orbRep_orbSimplex {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ}
    (g : ZMod p) (u : OrderedTargetSimplex p M α k) : orbRep (orbSimplex g u) = orbRep u := by
  classical
  have horb : Finset.univ.image (fun h : ZMod p ↦ orbSimplex h (orbSimplex g u)) =
      Finset.univ.image (fun h : ZMod p ↦ orbSimplex h u) := by
    ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h, hh⟩ ↦ ⟨h + g, by rwa [orbSimplex_add]⟩,
      fun ⟨h, hh⟩ ↦ ⟨h - g, by rwa [sub_eq_add_neg, ← orbSimplex_add, add_assoc, neg_add_cancel,
        add_zero]⟩⟩
  have h1 : orbRep (orbSimplex g u) = (orbSet_nonempty (orbSimplex g u)).choose := rfl
  have h2 : orbRep u = (orbSet_nonempty u).choose := rfl
  rw [h1, h2]
  have hsub : (⟨Finset.univ.image (fun h : ZMod p ↦ orbSimplex h (orbSimplex g u)),
      orbSet_nonempty (orbSimplex g u)⟩ :
      {s : Finset (OrderedTargetSimplex p M α k) // s.Nonempty}) =
      ⟨Finset.univ.image (fun h : ZMod p ↦ orbSimplex h u), orbSet_nonempty u⟩ :=
    Subtype.ext horb
  exact congrArg (fun S : {s : Finset
      (OrderedTargetSimplex p M α k) // s.Nonempty} ↦ S.property.choose)
    hsub

private lemma exists_orbSimplex_orbRep {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ}
    (u : OrderedTargetSimplex p M α k) : ∃ g : ZMod p, orbSimplex g (orbRep u) = u := by
  classical
  rcases Finset.mem_image.mp (orbSet_nonempty u).choose_spec with ⟨g, _, hg⟩
  have hrep : orbRep u = orbSimplex g u := hg.symm
  exact ⟨-g, by rw [hrep, ← orbSimplex_add, neg_add_cancel, orbSimplex_zero]⟩

private lemma exact_ker_sigL {p M : ℕ} [Fact p.Prime] {α : Fin M → ℕ}
    (hα_lt : ∀ j : Fin M, α j ≤ p - 1) (k : ℕ) {x : ChainL p M α k}
    (hx : sigL α k x = 0) : ∃ y : ChainL p M α k, tauL α k y = x := by
  classical
  have hp_gt1 : 1 < p := Fact.out (p := Nat.Prime p) |>.one_lt
  have : Fact (1 < p) := ⟨hp_gt1⟩
  let _ : Fintype (OrderedTargetSimplex p M α k) := Subtype.fintype _
  choose idx hidx using (exists_orbSimplex_orbRep (p := p) (M := M) (α := α) (k := k))
  have hidx_step : ∀ (g : ZMod p) (u : OrderedTargetSimplex p M α k),
      idx (orbSimplex g u) = g + idx u := fun g u ↦
    orbSimplex_free hα_lt (orbRep u) (by
      rw [orbSimplex_add, hidx u, ← orbRep_orbSimplex g u, hidx (orbSimplex g u)])
  let coeff (u : OrderedTargetSimplex p M α k) : ZMod p :=
    orbSign (idx u) (orbRep u) *
      ∑ m ∈ Finset.range ((idx u).val + 1),
        orbSign (m : ZMod p) (orbRep u) * x (orbSimplex (m : ZMod p) (orbRep u))
  refine ⟨Finsupp.equivFunOnFinite.symm coeff, ?_⟩
  ext u
  have htau : tauL α k (Finsupp.equivFunOnFinite.symm coeff) u =
      coeff u - orbSign (-1) u * coeff (orbSimplex (-1) u) := by
    simp only [tauL, LinearMap.sub_apply, LinearMap.id_apply, FunLike.coe_sub, Pi.sub_apply,
      shiftL_apply_orb, Finsupp.equivFunOnFinite]; rfl
  rw [htau]
  have hsign_rel :
      orbSign (-1) u * orbSign (idx (orbSimplex (-1) u)) (orbRep (orbSimplex (-1) u)) =
        orbSign (idx u) (orbRep u) := by
    rw [orbRep_orbSimplex, hidx_step]
    have hadd := orbSign_add (-1) (idx u) (orbRep u)
    rw [hidx u] at hadd
    calc
      orbSign (-1) u * orbSign (-1 + idx u) (orbRep u)
        = orbSign (-1) u * (orbSign (idx u) (orbRep u) * orbSign (-1) u) := by rw [hadd]
      _ = (orbSign (-1) u * orbSign (-1) u) * orbSign (idx u) (orbRep u) := by ring
      _ = orbSign (idx u) (orbRep u) := by rw [orbSign_sq, one_mul]
  have hterm2 : orbSign (-1) u * coeff (orbSimplex (-1) u) =
      orbSign (idx u) (orbRep u) *
        ∑ m ∈ Finset.range ((idx (orbSimplex (-1) u)).val + 1),
          orbSign (m : ZMod p) (orbRep u) * x (orbSimplex (m : ZMod p) (orbRep u)) := by
    dsimp only [coeff]; rw [← mul_assoc, hsign_rel, orbRep_orbSimplex]
  rw [hterm2]
  rcases Nat.eq_zero_or_pos (idx u).val with h0 | hpos
  · have hi0 : idx u = 0 := ZMod.val_injective p (by simpa [ZMod.val_zero] using h0)
    have hu_rep : orbRep u = u := by simpa [hi0, orbSimplex_zero] using hidx u
    have hval_neg1 : (idx (orbSimplex (-1) u)).val = p - 1 := by
      rw [hidx_step, hi0, add_zero]
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      exact ZMod.val_neg_one q
    have hc1 : coeff u = x u := by
      simp [coeff, hi0, orbSign_zero, orbSimplex_zero, hu_rep]
    have hsum_zero : ∑ m ∈ Finset.range p,
        orbSign (m : ZMod p) (orbRep u) * x (orbSimplex (m : ZMod p) (orbRep u)) = 0 := by
      have hsig := congrFun (congrArg DFunLike.coe hx) (orbRep u)
      rw [zero_apply, sigL, LinearMap.sum_apply, sum_apply] at hsig
      have hbij : ∑ m ∈ Finset.range p,
            orbSign (m : ZMod p) (orbRep u) * x (orbSimplex (m : ZMod p) (orbRep u)) =
          ∑ g : ZMod p, shiftL α g k x (orbRep u) := by
        refine Finset.sum_nbij (fun m : ℕ ↦ -(m : ZMod p)) (fun _ _ ↦ Finset.mem_univ _)
          ?_ ?_ ?_
        · intro m₁ hm₁ m₂ hm₂ heq
          have hm1 : m₁ < p := Finset.mem_range.mp hm₁
          have hm2 : m₂ < p := Finset.mem_range.mp hm₂
          have h1 := congrArg ZMod.val (neg_inj.mp heq)
          rwa [ZMod.val_natCast_of_lt hm1, ZMod.val_natCast_of_lt hm2] at h1
        · intro g _
          exact ⟨(-g).val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt _)),
            by dsimp only; rw [ZMod.natCast_zmod_val, neg_neg]⟩
        · intro m _; simp [shiftL_apply_orb]
      rw [hbij, hsig]
    rw [hc1, hval_neg1, Nat.sub_add_cancel hp_gt1.pos, hsum_zero, mul_zero, sub_zero]
  · obtain ⟨r, hr⟩ : ∃ r : ℕ, (idx u).val = r + 1 := ⟨(idx u).val - 1, by omega⟩
    have hr_lt : r < p := by have := ZMod.val_lt (idx u); omega
    have hi_eq : idx u = (r : ZMod p) + 1 := by
      have := ZMod.natCast_zmod_val (idx u)
      rw [hr, Nat.cast_add, Nat.cast_one] at this; exact this.symm
    have hval_prev : (idx (orbSimplex (-1) u)).val = r := by
      rw [hidx_step, hi_eq, show (-1 : ZMod p) + ((r : ZMod p) + 1) = (r : ZMod p) by ring]
      exact ZMod.val_natCast_of_lt hr_lt
    simp only [coeff, hr, hval_prev, ← mul_sub, Finset.sum_range_succ, add_sub_cancel_left]
    have hm_eq : ((r + 1 : ℕ) : ZMod p) = idx u := by rw [hi_eq, Nat.cast_add, Nat.cast_one]
    rw [hm_eq, ← mul_assoc, orbSign_sq, one_mul, hidx u]

private lemma exact_ker_tauL {p M : ℕ} [Fact p.Prime] {α : Fin M → ℕ}
    (hα_lt : ∀ j : Fin M, α j ≤ p - 1) (k : ℕ) {x : ChainL p M α k}
    (hx : tauL α k x = 0) : ∃ y : ChainL p M α k, sigL α k y = x := by
  classical
  let _ : Fintype (OrderedTargetSimplex p M α k) := Subtype.fintype _
  have hshift1 : shiftL α 1 k x = x := (sub_eq_zero.mp hx).symm
  have hshift_nat : ∀ m : ℕ, shiftL α (m : ZMod p) k x = x := by
    intro m; induction m with
    | zero => rw [Nat.cast_zero]; exact shiftL_zero α k x
    | succ m ih => rw [Nat.cast_succ, add_comm, shiftL_add, ih, hshift1]
  have hshift_all : ∀ g : ZMod p, shiftL α g k x = x := fun g ↦ by
    simpa [ZMod.natCast_zmod_val] using hshift_nat g.val
  let coeff (u : OrderedTargetSimplex p M α k) : ZMod p := if u = orbRep u then x u else 0
  refine ⟨Finsupp.equivFunOnFinite.symm coeff, ?_⟩
  ext u
  rcases exists_orbSimplex_orbRep u with ⟨g₀, hg₀⟩
  simp only [sigL, LinearMap.sum_apply, sum_apply, shiftL_apply_orb,
    Finsupp.equivFunOnFinite]
  change ∑ g : ZMod p, orbSign (-g) u * coeff (orbSimplex (-g) u) = x u
  rw [Fintype.sum_eq_single g₀]
  · have hrep_fixed : orbRep (orbRep u) = orbRep u := by
      have h := orbRep_orbSimplex g₀ (orbRep u); rw [hg₀] at h; exact h.symm
    have horb_g0 : orbSimplex (-g₀) u = orbRep u := by
      have h0 : orbSimplex (-g₀) (orbSimplex g₀ (orbRep u)) = orbRep u := by
        rw [← orbSimplex_add, neg_add_cancel, orbSimplex_zero]
      rwa [hg₀] at h0
    have hcoeff : coeff (orbSimplex (-g₀) u) = x (orbRep u) := by
      dsimp only [coeff]; rw [horb_g0, ite_eq_left hrep_fixed.symm]
    rw [hcoeff]
    have hinv := congrFun (congrArg DFunLike.coe (hshift_all g₀)) u
    rw [shiftL_apply_orb, horb_g0] at hinv
    exact hinv
  · intro g hg
    have hne_rep : orbSimplex (-g) u ≠ orbRep (orbSimplex (-g) u) := by
      rw [orbRep_orbSimplex]
      intro heq
      have heq' : orbSimplex (-g + g₀) (orbRep u) = orbSimplex 0 (orbRep u) := by
        rw [orbSimplex_add, hg₀, orbSimplex_zero]; exact heq
      have h0 : -g + g₀ = 0 := orbSimplex_free hα_lt (orbRep u) heq'
      exact hg (eq_of_sub_eq_zero (by linear_combination -h0))
    simp [coeff, hne_rep]

private lemma chainL_eq_zero_of_sum_le {p M : ℕ} [NeZero p] {α : Fin M → ℕ} {k : ℕ}
    (hk : ∑ j : Fin M, α j ≤ k) (x : ChainL p M α k) : x = 0 := by
  classical
  ext u
  exfalso
  have hcard : (Finset.univ.image u.val).card = k + 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ u.property.1.injective (congrArg vlKey h),
      Finset.card_fin]
  have hle := card_le_sum_of_isTargetSimplex u.property.2
  omega

private noncomputable def pushBToL {p n M : ℕ} [NeZero p] (α : Fin M → ℕ)
    (lam : ZMod.JoinPoset p n → VL p M)
    (hlam_simp : ∀ {k : ℕ} (u : ZMod.JoinChainSimplex p n k),
      IsTargetSimplex α (Finset.univ.image (lam ∘ u.val))) (k : ℕ) :
    ZMod.ChainB p n k →ₗ[ZMod p] ChainL p M α k :=
  Finsupp.linearCombination (ZMod p) fun u ↦ altTerm α (lam ∘ u.val) (hlam_simp u)

private lemma augL_pushBToL {p n M : ℕ} [NeZero p] {α : Fin M → ℕ}
    {lam : ZMod.JoinPoset p n → VL p M}
    (hlam_simp : ∀ {k : ℕ} (u : ZMod.JoinChainSimplex p n k),
      IsTargetSimplex α (Finset.univ.image (lam ∘ u.val))) (x : ZMod.ChainB p n 0) :
    augL α (pushBToL α lam hlam_simp 0 x) = ZMod.augB p n x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | single u c =>
    simp only [pushBToL, Finsupp.linearCombination_single, map_smul, augL_altTerm_zero,
      ZMod.augB_single, smul_eq_mul, mul_one]

private lemma bdryL_pushBToL {p n M : ℕ} [NeZero p] {α : Fin M → ℕ}
    {lam : ZMod.JoinPoset p n → VL p M}
    (hlam_simp : ∀ {k : ℕ} (u : ZMod.JoinChainSimplex p n k),
      IsTargetSimplex α (Finset.univ.image (lam ∘ u.val)))
    (k : ℕ) (x : ZMod.ChainB p n (k + 1)) :
    bdryL α k (pushBToL α lam hlam_simp (k + 1) x) =
      pushBToL α lam hlam_simp k (ZMod.bdryB p n k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | single u c =>
    simp only [pushBToL, Finsupp.linearCombination_single, ZMod.bdryB_single, map_smul, map_sum,
      bdryL_altTerm]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [one_smul]; rfl

private lemma shiftL_pushBToL {p n M : ℕ} [NeZero p] {α : Fin M → ℕ}
    {lam : ZMod.JoinPoset p n → VL p M}
    (hlam_eq : ∀ (g : ZMod p) (S : ZMod.JoinPoset p n),
      lam (ZMod.shiftJoinPoset g S) = shiftVL g (lam S))
    (hlam_simp : ∀ {k : ℕ} (u : ZMod.JoinChainSimplex p n k),
      IsTargetSimplex α (Finset.univ.image (lam ∘ u.val)))
    (g : ZMod p) (k : ℕ) (x : ZMod.ChainB p n k) :
    shiftL α g k (pushBToL α lam hlam_simp k x) =
      pushBToL α lam hlam_simp k (ZMod.shiftB g k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [map_add, hx₁, hx₂]
  | single u c =>
    simp only [pushBToL, Finsupp.linearCombination_single, ZMod.shiftB_single, map_smul,
      shiftL_altTerm]
    congr 1
    exact show altTerm α (shiftVL g ∘ lam ∘ u.val) _ =
      altTerm α (lam ∘ ZMod.shiftJoinPoset g ∘ u.val) _ by
      congr 1; funext r; exact (hlam_eq g (u.val r)).symm

private lemma smith_obstruction {p n M : ℕ} [Fact p.Prime] {α : Fin M → ℕ}
    (hα_lt : ∀ j : Fin M, α j ≤ p - 1) (hsum : ∑ j : Fin M, α j < n)
    (lam : ZMod.JoinPoset p n → VL p M)
    (hlam_eq : ∀ (g : ZMod p) (S : ZMod.JoinPoset p n),
      lam (ZMod.shiftJoinPoset g S) = shiftVL g (lam S))
    (hlam_simp : ∀ {k : ℕ} (u : ZMod.JoinChainSimplex p n k),
      IsTargetSimplex α (Finset.univ.image (lam ∘ u.val))) : False := by
  have hp_pos : 0 < p := Fact.out (p := Nat.Prime p) |>.pos
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hsum
  let φ (k : ℕ) : ZMod.ChainA p n k →ₗ[ZMod p] ChainL p M α k :=
    (pushBToL α lam hlam_simp k).comp (ZMod.sdA p n k)
  have hφ_aug : ∀ x : ZMod.ChainA p n 0, augL α (φ 0 x) = ZMod.augA p n x := fun x ↦ by
    simp only [φ, LinearMap.comp_apply, augL_pushBToL, ZMod.augB_sdA]
  have hφ_bdry : ∀ (k : ℕ) (x : ZMod.ChainA p n (k + 1)),
      bdryL α k (φ (k + 1) x) = φ k (ZMod.bdryA p n k x) := fun k x ↦ by
    simp only [φ, LinearMap.comp_apply, bdryL_pushBToL, ZMod.bdryB_sdA]
  have hφ_shift : ∀ (g : ZMod p) (k : ℕ) (x : ZMod.ChainA p n k),
      shiftL α g k (φ k x) = φ k (ZMod.shiftA g k x) := fun g k x ↦ by
    simp only [φ, LinearMap.comp_apply, shiftL_pushBToL hlam_eq, ZMod.shiftB_sdA]
  let tauA (k : ℕ) : ZMod.ChainA p n k →ₗ[ZMod p] ZMod.ChainA p n k :=
    LinearMap.id - ZMod.shiftA (1 : ZMod p) k
  let sigA (k : ℕ) : ZMod.ChainA p n k →ₗ[ZMod p] ZMod.ChainA p n k :=
    ∑ g : ZMod p, ZMod.shiftA g k
  have hφ_tau : ∀ (k : ℕ) (x : ZMod.ChainA p n k), tauL α k (φ k x) = φ k (tauA k x) :=
    fun k x ↦ by simp [tauL, tauA, map_sub, hφ_shift]
  have hφ_sig : ∀ (k : ℕ) (x : ZMod.ChainA p n k), sigL α k (φ k x) = φ k (sigA k x) :=
    fun k x ↦ by simp [sigL, sigA, map_sum, hφ_shift]
  have hbdry_tauA : ∀ (k : ℕ) (x : ZMod.ChainA p n (k + 1)),
      ZMod.bdryA p n k (tauA (k + 1) x) = tauA k (ZMod.bdryA p n k x) := fun k x ↦ by
    simp [tauA, map_sub, ZMod.bdryA_shiftA]
  have hbdry_sigA : ∀ (k : ℕ) (x : ZMod.ChainA p n (k + 1)),
      ZMod.bdryA p n k (sigA (k + 1) x) = sigA k (ZMod.bdryA p n k x) := fun k x ↦ by
    simp [sigA, map_sum, ZMod.bdryA_shiftA]
  have hsig_tauA : ∀ (k : ℕ) (x : ZMod.ChainA p n k), sigA k (tauA k x) = 0 := fun k x ↦ by
    simp only [sigA, tauA, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
      map_sub, ← ZMod.shiftA_add]
    exact sub_eq_zero.mpr
      ((Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun g ↦ ZMod.shiftA g k x)).symm)
  have htau_sigA : ∀ (k : ℕ) (x : ZMod.ChainA p n k), tauA k (sigA k x) = 0 := fun k x ↦ by
    simp only [sigA, tauA, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
      map_sum, ← ZMod.shiftA_add]
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr
      ((Equiv.sum_comp (Equiv.addLeft (1 : ZMod p)) (fun g ↦ ZMod.shiftA g k x)).symm)
  let opA (m k : ℕ) : ZMod.ChainA p n k →ₗ[ZMod p] ZMod.ChainA p n k :=
    if Even m then tauA k else sigA k
  let opL (m k : ℕ) : ChainL p M α k →ₗ[ZMod p] ChainL p M α k :=
    if Even m then tauL α k else sigL α k
  have hop_comm : ∀ (m k : ℕ) (x : ZMod.ChainA p n k), opL m k (φ k x) = φ k (opA m k x) := by
    intro m k x; dsimp only [opA, opL]; split_ifs <;> [exact hφ_tau k x; exact hφ_sig k x]
  have hopA_bdry : ∀ (m k : ℕ) (x : ZMod.ChainA p n (k + 1)),
      ZMod.bdryA p n k (opA m (k + 1) x) = opA m k (ZMod.bdryA p n k x) := by
    intro m k x; dsimp only [opA]; split_ifs <;> [exact hbdry_tauA k x; exact hbdry_sigA k x]
  have hopL_bdry : ∀ (m k : ℕ) (x : ChainL p M α (k + 1)),
      bdryL α k (opL m (k + 1) x) = opL m k (bdryL α k x) := by
    intro m k x; dsimp only [opL]; split_ifs <;> [exact bdryL_tauL α k x; exact bdryL_sigL α k x]
  have hopA_comp : ∀ (m k : ℕ) (x : ZMod.ChainA p n k), opA (m + 1) k (opA m k x) = 0 := by
    intro m k x; dsimp only [opA]
    by_cases hm : Even m
    · have hm1 : ¬ Even (m + 1) := by rwa [Nat.even_add_one, not_not]
      simp only [hm, hm1, ↓reduceIte]; exact hsig_tauA k x
    · have hm1 : Even (m + 1) := by rwa [Nat.even_add_one]
      simp only [hm, hm1, ↓reduceIte]; exact htau_sigA k x
  have hopL_exact : ∀ (m k : ℕ) (x : ChainL p M α k),
      opL m k x = 0 → ∃ y : ChainL p M α k, opL (m + 1) k y = x := by
    intro m k x hx; dsimp only [opL] at hx ⊢
    by_cases hm : Even m
    · have hm1 : ¬ Even (m + 1) := by rwa [Nat.even_add_one, not_not]
      simp only [hm, hm1, ↓reduceIte] at hx ⊢; exact exact_ker_tauL hα_lt k hx
    · have hm1 : Even (m + 1) := by rwa [Nat.even_add_one]
      simp only [hm, hm1, ↓reduceIte] at hx ⊢; exact exact_ker_sigL hα_lt k hx
  have hopL_add_two : ∀ (m k : ℕ), opL (m + 2) k = opL m k := fun m k ↦ by
    dsimp only [opL]
    have hpar : Even (m + 2) ↔ Even m := by simp [Nat.even_add_one]
    by_cases hm : Even m <;> simp [hm, hpar]
  have haug_sigL : ∀ w : ChainL p M α 0, augL α (sigL α 0 w) = 0 := fun w ↦ by
    simp only [sigL, LinearMap.sum_apply, map_sum, augL_shiftL, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have haug_bdryL : ∀ z : ChainL p M α 1, augL α (bdryL α 0 z) = 0 := fun z ↦
    LinearMap.congr_fun (ZMod.simpAug_comp_simpBdry p orderedTargetPred_face) z
  have hbdry_bdryL : ∀ (k : ℕ) (z : ChainL p M α (k + 2)), bdryL α k (bdryL α (k + 1) z) = 0 :=
    fun k z ↦ LinearMap.congr_fun (ZMod.simpBdry_comp_simpBdry p orderedTargetPred_face k) z
  have hstep : ∀ k : ℕ, k < n →
      ∃ c : ZMod.ChainA p n k,
        (∀ (w : ChainL p M α k) (z : ChainL p M α (k + 1)),
          φ k c = opL (k + 1) k w + bdryL α k z → False) ∧
        (k + 1 < n → ∃ c' : ZMod.ChainA p n (k + 1), ZMod.bdryA p n k c' = opA k k c) := by
    intro k
    induction k with
    | zero =>
      intro _
      let c0 : ZMod.ChainA p n 0 := Finsupp.single (ZMod.mkStrictJoinZero (⟨0, hn_pos⟩, 0)) 1
      have haug0 : ZMod.augA p n c0 = 1 := ZMod.augA_single _ _
      refine ⟨c0, ?_, ?_⟩
      · intro w z hz
        have h1 : (1 : ZMod p) = 0 := by
          calc
            (1 : ZMod p) = ZMod.augA p n c0 := haug0.symm
            _ = augL α (φ 0 c0) := (hφ_aug c0).symm
            _ = augL α (sigL α 0 w + bdryL α 0 z) := by rw [hz]; simp [opL]
            _ = augL α (sigL α 0 w) + augL α (bdryL α 0 z) := map_add _ _ _
            _ = 0 := by rw [haug_sigL, haug_bdryL, add_zero]
        exact one_ne_zero h1
      · intro hn2
        have haug_tau : ZMod.augA p n (opA 0 0 c0) = 0 := by
          simp [opA, tauA, map_sub, ZMod.augA_shiftA]
        exact ZMod.acyclicA_zero hn2 (opA 0 0 c0) haug_tau
    | succ m ih =>
      intro hm1
      rcases ih (Nat.lt_of_succ_lt hm1) with ⟨cm, hcontra_m, hlift_m⟩
      rcases hlift_m hm1 with ⟨cm1, hbdry_cm1⟩
      refine ⟨cm1, ?_, ?_⟩
      · intro w z hz
        have hker : opL m m (φ m cm - bdryL α m w) = 0 := by
          rw [map_sub, hop_comm, ← hbdry_cm1, ← hφ_bdry, hz, map_add, hopL_bdry,
            hbdry_bdryL, add_zero, hopL_add_two, sub_self]
        rcases hopL_exact m m _ hker with ⟨w', hw'⟩
        exact hcontra_m w' w (eq_add_of_sub_eq hw'.symm)
      · intro hm2
        have hbdry_op : ZMod.bdryA p n m (opA (m + 1) (m + 1) cm1) = 0 := by
          rw [hopA_bdry, hbdry_cm1, hopA_comp]
        exact ZMod.acyclicA_succ m (by omega) (opA (m + 1) (m + 1) cm1) hbdry_op
  rcases hstep (n - 1) (by omega) with ⟨ctop, hcontra, _⟩
  exact hcontra 0 0 (by
    rw [map_zero, map_zero, add_zero]
    exact chainL_eq_zero_of_sum_le (by omega) (φ (n - 1) ctop))

end TargetAndSmith

/-! ### Meunier's Discrete `ℤ_p`-Tucker Lemma and Concrete Witnesses -/

namespace ZMod

/-- **Meunier's Discrete `ℤ_p`-Tucker Lemma**: for any prime `p`, `n ≥ 1`, `M ≥ 0`, multiplicity
bounds `α : Fin M → ℕ` with `α j ≤ p - 1` for all `j` and `∑ j, α j < n`, and any
`ZMod p`-equivariant labeling `lam : SignedPoset p n → ZMod p × Fin M`, there exist an index
`j₀ : Fin M` and a comparable chain `x : Fin (α j₀ + 1) → SignedPoset p n` with common
second label `j₀` and pairwise distinct first labels in `ZMod p`. -/
theorem exists_chain_of_equivariant_labeling
    {p n M : ℕ} [Fact p.Prime] (α : Fin M → ℕ)
    (hα_lt : ∀ j : Fin M, α j ≤ p - 1)
    (hsum : ∑ j : Fin M, α j < n)
    (lam : SignedPoset p n → ZMod p × Fin M)
    (hlam : ∀ (g : ZMod p) (x : SignedPoset p n),
      lam (signedPosetShift g x) = (g + (lam x).1, (lam x).2)) :
    ∃ (j₀ : Fin M) (x : Fin (α j₀ + 1) → SignedPoset p n),
      (∀ r s : Fin (α j₀ + 1), r ≤ s → SignedLe (x r).val (x s).val) ∧
      (∀ r : Fin (α j₀ + 1), (lam (x r)).2 = j₀) ∧
      Function.Injective (fun r ↦ (lam (x r)).1) := by
  classical
  by_contra hno
  have hlam_simp : ∀ {k : ℕ} (u : JoinChainSimplex p n k),
      IsTargetSimplex α (Finset.univ.image ((lam ∘ joinToSignedPoset) ∘ u.val)) := by
    intro k u j
    by_contra hgt
    push Not at hgt
    let T : Finset (VL p M) := Finset.univ.image ((lam ∘ joinToSignedPoset) ∘ u.val)
    let Tj : Finset (VL p M) := T.filter (fun y ↦ y.2 = j)
    have hcard_ge : α j + 1 ≤ Tj.card := hgt
    have hpre : ∀ y ∈ Tj, ∃ r : Fin (k + 1), lam (joinToSignedPoset (u.val r)) = y := fun y hy ↦ by
      rcases Finset.mem_image.mp (Finset.mem_filter.mp hy).1 with ⟨r, _, hr⟩
      exact ⟨r, hr⟩
    choose pre hpre using hpre
    let R : Finset (Fin (k + 1)) := Tj.attach.image fun y ↦ pre y.val y.property
    have hR_card : α j + 1 ≤ R.card := by
      have hinj_pre : Function.Injective (fun y : {y // y ∈ Tj} ↦ pre y.val y.property) :=
          fun y₁ y₂ h ↦ by
        have h' : pre y₁.val y₁.property = pre y₂.val y₂.property := h
        exact Subtype.ext ((hpre y₁.val y₁.property).symm.trans
            (by rw [h']; exact hpre y₂.val y₂.property))
      rw [Finset.card_image_of_injective _ hinj_pre, Finset.card_attach]
      exact hcard_ge
    let e : Fin R.card ↪o Fin (k + 1) := R.orderEmbOfFin rfl
    let emb : Fin (α j + 1) → Fin (k + 1) := fun t ↦ e ⟨t.val, Nat.lt_of_lt_of_le t.isLt hR_card⟩
    have hemb_mono : StrictMono emb := fun t₁ t₂ ht ↦ e.strictMono ht
    refine hno ⟨j, fun t ↦ joinToSignedPoset (u.val (emb t)), ?_, ?_, ?_⟩
    · intro r s hrs
      exact signedLe_joinToSignedPoset_of_subset (u.property _ _ (hemb_mono.monotone hrs))
    · intro t
      dsimp only
      have hmemR : emb t ∈ R := Finset.orderEmbOfFin_mem R rfl _
      rcases Finset.mem_image.mp hmemR with ⟨⟨y, hy⟩, _, heq⟩
      rw [← heq, hpre y hy]
      exact (Finset.mem_filter.mp hy).2
    · intro t₁ t₂ h1
      dsimp only at h1
      have hmem1 : emb t₁ ∈ R := Finset.orderEmbOfFin_mem R rfl _
      have hmem2 : emb t₂ ∈ R := Finset.orderEmbOfFin_mem R rfl _
      rcases Finset.mem_image.mp hmem1 with ⟨⟨y₁, hy₁⟩, _, heq₁⟩
      rcases Finset.mem_image.mp hmem2 with ⟨⟨y₂, hy₂⟩, _, heq₂⟩
      have hlam1 : lam (joinToSignedPoset (u.val (emb t₁))) = y₁ := by rw [← heq₁, hpre y₁ hy₁]
      have hlam2 : lam (joinToSignedPoset (u.val (emb t₂))) = y₂ := by rw [← heq₂, hpre y₂ hy₂]
      have hy_eq : y₁ = y₂ := Prod.ext (by simpa [hlam1, hlam2] using h1)
        ((Finset.mem_filter.mp hy₁).2.trans (Finset.mem_filter.mp hy₂).2.symm)
      have hemb_eq : emb t₁ = emb t₂ := by rw [← heq₁, ← heq₂]; congr 1
      exact hemb_mono.injective hemb_eq
  exact smith_obstruction hα_lt hsum (lam ∘ joinToSignedPoset)
    (fun g S ↦ by simp only [Function.comp_apply, joinToSignedPoset_shiftJoinPoset, hlam]; rfl)
    hlam_simp

/-- Concrete `p = 3, n = 2, M = 1, α = fun _ ↦ 1` instantiation of Meunier's `ℤ_p`-Tucker lemma:
every `ZMod 3`-equivariant labeling of `SignedPoset 3 2` into `ZMod 3 × Fin 1` contains a
comparable pair `x₀ ≤ x₁` with distinct labels in `ZMod 3`. -/
theorem exists_pair_signedPoset_three_two
    (lam : SignedPoset 3 2 → ZMod 3 × Fin 1)
    (hlam : ∀ (g : ZMod 3) (x : SignedPoset 3 2),
      lam (signedPosetShift g x) = (g + (lam x).1, (lam x).2)) :
    ∃ (x₀ x₁ : SignedPoset 3 2), SignedLe x₀.val x₁.val ∧ (lam x₀).1 ≠ (lam x₁).1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨j₀, x, hle, _, hinj⟩ :=
    exists_chain_of_equivariant_labeling (p := 3) (n := 2) (M := 1) (fun _ ↦ 1)
      (fun _ ↦ by decide) (by decide) lam hlam
  exact ⟨x 0, x 1, hle 0 1 (by decide), fun h ↦ absurd (hinj h) (by decide)⟩

/-- Concrete witness for `p = 3, n = 2, M = 1` using the equivariant first-nonzero-coordinate
labeling on `SignedPoset 3 2`: there exists a comparable pair `x₀ ≤ x₁` with distinct first
labels. -/
theorem exists_chain_firstCoord_three_two :
    ∃ (x₀ x₁ : SignedPoset 3 2),
      SignedLe x₀.val x₁.val ∧
      (match x₀.val 0 with | some a => a | none => (x₀.val 1).getD 0) ≠
        (match x₁.val 0 with | some a => a | none => (x₁.val 1).getD 0) := by
  refine ⟨⟨![none, some (0 : ZMod 3)], ⟨1, by simp⟩⟩,
    ⟨![some (1 : ZMod 3), some (0 : ZMod 3)], ⟨0, by simp⟩⟩, ?_, by decide⟩
  intro i a hi
  fin_cases i
  · simp at hi
  · simpa using hi

/-- Sharpness of the threshold `∑ j, α j < n` in Meunier's `ℤ_p`-Tucker lemma: for every prime `p`
and `n : ℕ`, taking `M = n` and `α = fun _ ↦ 1` gives `∑ j, α j = n`, and the equivariant
first-nonzero-coordinate labeling `SignedPoset p n → ZMod p × Fin n` admits no comparable pair
with equal second coordinate and distinct first coordinates. -/
theorem exists_equivariant_labeling_no_chain_at_threshold
    {p n : ℕ} [Fact p.Prime] :
    ∃ (lam : SignedPoset p n → ZMod p × Fin n),
      (∀ (g : ZMod p) (x : SignedPoset p n),
        lam (signedPosetShift g x) = (g + (lam x).1, (lam x).2)) ∧
      ¬ ∃ (j₀ : Fin n) (x : Fin 2 → SignedPoset p n),
          (∀ r s : Fin 2, r ≤ s → SignedLe (x r).val (x s).val) ∧
          (∀ r : Fin 2, (lam (x r)).2 = j₀) ∧
          Function.Injective (fun r ↦ (lam (x r)).1) := by
  classical
  let firstIdx (x : SignedPoset p n) : Fin n :=
    (Finset.univ.filter (fun i : Fin n ↦ (x.val i).isSome)).min'
      (let ⟨i, hi⟩ := x.property; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  have hfirst_isSome : ∀ x : SignedPoset p n, (x.val (firstIdx x)).isSome := fun x ↦ by
    have hmem := Finset.min'_mem (Finset.univ.filter (fun i : Fin n ↦ (x.val i).isSome))
      (let ⟨i, hi⟩ := x.property; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
    exact (Finset.mem_filter.mp hmem).2
  have hfirst_shift : ∀ (g : ZMod p) (x : SignedPoset p n),
      firstIdx (signedPosetShift g x) = firstIdx x := fun g x ↦ by
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ ((signedPosetShift g x).val i).isSome) =
        Finset.univ.filter (fun i : Fin n ↦ (x.val i).isSome) := by
      ext i; simp
    simp only [firstIdx, hfilt]
  let lam (x : SignedPoset p n) : ZMod p × Fin n :=
    ((x.val (firstIdx x)).get (hfirst_isSome x), firstIdx x)
  refine ⟨lam, fun g x ↦ ?_, ?_⟩
  · refine Prod.ext ?_ (hfirst_shift g x)
    change ((signedShift g x.val) (firstIdx (signedPosetShift g x))).get _ =
      g + (x.val (firstIdx x)).get (hfirst_isSome x)
    have hval : (signedShift g x.val) (firstIdx (signedPosetShift g x)) =
        some (g + (x.val (firstIdx x)).get (hfirst_isSome x)) := by
      rw [hfirst_shift, signedShift_apply]
      conv_lhs => rw [← Option.some_get (hfirst_isSome x)]
      rfl
    exact Option.some.inj ((Option.some_get _).trans hval)
  · rintro ⟨j₀, x, hle, h2, hinj⟩
    have hj0 : firstIdx (x 0) = j₀ := h2 0
    have hj1 : firstIdx (x 1) = j₀ := h2 1
    have h0some : (x 0).val j₀ = some ((lam (x 0)).1) := by simp [lam, hj0]
    have h1some : (x 1).val j₀ = some ((lam (x 1)).1) := by simp [lam, hj1]
    have h1eq : (x 1).val j₀ = some ((lam (x 0)).1) := hle 0 1 (by decide) j₀ _ h0some
    have hlab : (lam (x 0)).1 = (lam (x 1)).1 := Option.some.inj (h1eq.symm.trans h1some)
    exact absurd (hinj hlab) (by decide)

end ZMod
