module

public import PaperLib.SetTheory.Cardinal.NormalIdeal

/-!
# Suitable Ideal Parameters and the Weakly Precipitous Game $\Game(\mathbb{J})$

This module formalizes Shelah's $OB_2$ suitable parameters of fine normal ideals and Jech–Eisworth's
parameterized weakly precipitous infinite game $\Game(\mathbb{J})$ on an ordered set `α`:

1. **Suitable parameters (`Order.Ideal.IsSuitableParam`)**: a family
   `𝕁 : Set (Order.Ideal (Set α))` of ideals on a preorder `α` is a *suitable parameter* if every
   `J ∈ 𝕁` is a fine normal ideal (`Order.Ideal.IsFineNormal`), `𝕁` possesses a `≤`-least element
   $\min(\mathbb{J}) \in \mathbb{J}$, and for every `J ∈ 𝕁` and `J`-positive set `A ∉ J` there is
   an ideal `I ∈ 𝕁` extending `J.restrict A`. Every suitable parameter is nonempty with a unique
   minimum (`Order.Ideal.IsSuitableParam.minIdeal`), is closed under passing to upper cones
   `{I ∈ 𝕁 | J ≤ I}` (`Order.Ideal.IsSuitableParam.tail`), and includes both the full family
   `{J | J.IsFineNormal}` on `(ℵ₁ : Cardinal.{u}).ord.ToType` (with minimum
   `Order.nonstationaryIdeal`) and the restriction family `{J₀.restrict A | A ∉ J₀}` of any fine
   normal ideal `J₀` (`Order.Ideal.IsFineNormal.isSuitableParam_image_restrict`).
2. **The weakly precipitous game $\Game(\mathbb{J})$**: in a play of $\Game(\mathbb{J})$ beyond
   `J_start`, Player I (`Empty`) and Player II (`Non-empty`) alternate for `n : ℕ` stages:
   setting `J_{-1} := J_start`, at stage `n` Player I plays a `J_{n-1}`-positive subset
   `A_n ⊆ α` and Player II responds with an ideal `J_n ∈ 𝕁` satisfying
   `(J_{n-1}).restrict A_n ≤ J_n`. Player I wins the infinite run iff `⋂ n : ℕ, A_n = ∅`.
   We model Player I strategies via `Order.Ideal.WeaklyPrecipitousStrategy α`, define validity
   (`IsLegalPartialPlay`, `WeaklyPrecipitousStrategy.IsLegalFrom`,
   `WeaklyPrecipitousStrategy.IsLegalResponse`) and winning strategies
   (`WeaklyPrecipitousStrategy.IsWinningFrom`), prove that every valid strategy admits a full
   infinite valid response (`Order.Ideal.IsSuitableParam.exists_isLegalResponse`), and extract
   nonempty-intersection counter-plays against any valid non-winning strategy
   (`Order.Ideal.WeaklyPrecipitousStrategy.exists_nonempty_iInter_of_not_isWinningFrom`).
3. **Weakly precipitous and everywhere weakly precipitous parameters**:
   `Order.Ideal.IsWeaklyPrecipitous` asserts that `𝕁` is a suitable parameter on which Player I has
   no winning strategy from `min(𝕁)`, while `Order.Ideal.IsEverywhereWeaklyPrecipitous` asserts
   that every tail
   `{I ∈ 𝕁 | J ≤ I}` (`J ∈ 𝕁`) is weakly precipitous, proved equivalent to the absence of a
   Player I winning strategy in $\Game(\mathbb{J})$ beyond every `J ∈ 𝕁`
   (`Order.Ideal.isEverywhereWeaklyPrecipitous_iff`).
4. **Canonical witnesses under standard Lean axioms**: `{Order.Ideal.principal ({(⊤ : WithTop
   ℕ)}ᶜ)}` on `WithTop ℕ` is a
   nontrivial positive witness of `Order.Ideal.IsEverywhereWeaklyPrecipitous` (hence
   `Order.Ideal.IsWeaklyPrecipitous`), whereas `(∅ : Set (Order.Ideal (Set α)))` refutes
   `IsSuitableParam` and `IsWeaklyPrecipitous`, and the constant `Set.univ` strategy vs. the
   constant `∅` strategy furnish concrete valid non-winning and invalid strategy benchmarks on
   `(ℵ₁ : Cardinal.{u}).ord.ToType`.

## Main declarations

- `Order.Ideal.IsSuitableParam`, `Order.Ideal.IsSuitableParam.nonempty`,
  `Order.Ideal.IsSuitableParam.minIdeal`, `Order.Ideal.IsSuitableParam.tail`,
  `Order.Ideal.IsFineNormal.isSuitableParam_image_restrict`,
  `Order.Ideal.isSuitableParam_setOf_isFineNormal`,
  `Order.Ideal.isSuitableParam_setOf_isFineNormal_aleph_one`
- `Order.Ideal.WeaklyPrecipitousStrategy`, `Order.Ideal.prevIdeal`,
  `Order.Ideal.IsLegalPartialPlay`, `Order.Ideal.WeaklyPrecipitousStrategy.IsLegalFrom`,
  `Order.Ideal.WeaklyPrecipitousStrategy.IsLegalResponse`,
  `Order.Ideal.WeaklyPrecipitousStrategy.IsWinningFrom`
- `Order.Ideal.IsSuitableParam.exists_isLegalResponse`,
  `Order.Ideal.WeaklyPrecipitousStrategy.exists_nonempty_iInter_of_not_isWinningFrom`
- `Order.Ideal.IsWeaklyPrecipitous`, `Order.Ideal.IsEverywhereWeaklyPrecipitous`,
  `Order.Ideal.isEverywhereWeaklyPrecipitous_iff`,
  `Order.Ideal.IsEverywhereWeaklyPrecipitous.isWeaklyPrecipitous`,
  `Order.Ideal.IsEverywhereWeaklyPrecipitous.tail`,
  `Order.Ideal.IsEverywhereWeaklyPrecipitous.exists_nonempty_iInter_of_isLegalFrom`
- `Order.Ideal.isEverywhereWeaklyPrecipitous_singleton_principal_compl_top`,
  `Order.Ideal.isEverywhereWeaklyPrecipitous_withTop_nat`,
  `Order.Ideal.not_isSuitableParam_empty`, `Order.Ideal.not_isWeaklyPrecipitous_empty`

## References

* Todd Eisworth, *Galvin's Conjecture and Weakly Precipitous Ideals*, arXiv:2307.07369 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Order.Ideal

section SuitableParam

variable {α : Type*} [Preorder α]

/-- A family `𝕁 : Set (Order.Ideal (Set α))` of ideals on a preorder `α` is a *suitable parameter*
(Shelah's $OB_2$) if:
1. every `J ∈ 𝕁` is a fine normal ideal (`J.IsFineNormal`);
2. `𝕁` possesses a `≤`-minimum element `J₀ ∈ 𝕁` (`∀ J ∈ 𝕁, J₀ ≤ J`); and
3. for every `J ∈ 𝕁` and every `J`-positive set `A ∉ J`, there exists `I ∈ 𝕁` extending
   `J.restrict A` (`J.restrict A ≤ I`). -/
def IsSuitableParam (𝕁 : Set (Order.Ideal (Set α))) : Prop :=
  (∀ J ∈ 𝕁, J.IsFineNormal) ∧
    (∃ J₀ ∈ 𝕁, ∀ J ∈ 𝕁, J₀ ≤ J) ∧
    (∀ J ∈ 𝕁, ∀ A : Set α, A ∉ J → ∃ I ∈ 𝕁, J.restrict A ≤ I)

/-- Unfolding equation for `Order.Ideal.IsSuitableParam`. -/
theorem isSuitableParam_def (𝕁 : Set (Order.Ideal (Set α))) :
    IsSuitableParam 𝕁 =
      ((∀ J ∈ 𝕁, J.IsFineNormal) ∧
        (∃ J₀ ∈ 𝕁, ∀ J ∈ 𝕁, J₀ ≤ J) ∧
        (∀ J ∈ 𝕁, ∀ A : Set α, A ∉ J → ∃ I ∈ 𝕁, J.restrict A ≤ I)) := rfl

/-- Characterization of `Order.Ideal.IsSuitableParam`. -/
@[simp, grind =]
theorem isSuitableParam_iff {𝕁 : Set (Order.Ideal (Set α))} :
    IsSuitableParam 𝕁 ↔
      (∀ J ∈ 𝕁, J.IsFineNormal) ∧
        (∃ J₀ ∈ 𝕁, ∀ J ∈ 𝕁, J₀ ≤ J) ∧
        (∀ J ∈ 𝕁, ∀ A : Set α, A ∉ J → ∃ I ∈ 𝕁, J.restrict A ≤ I) := Iff.rfl

/-- Every ideal belonging to a suitable parameter is fine normal. -/
theorem IsSuitableParam.isFineNormal {𝕁 : Set (Order.Ideal (Set α))} (h𝕁 : IsSuitableParam 𝕁)
    {J : Order.Ideal (Set α)} (hJ : J ∈ 𝕁) : J.IsFineNormal :=
  h𝕁.1 J hJ

/-- Every suitable parameter possesses a `≤`-least element (`IsLeast`). -/
theorem IsSuitableParam.exists_min {𝕁 : Set (Order.Ideal (Set α))} (h𝕁 : IsSuitableParam 𝕁) :
    ∃ J₀ ∈ 𝕁, ∀ J ∈ 𝕁, J₀ ≤ J :=
  h𝕁.2.1

/-- Every suitable parameter is nonempty. -/
theorem IsSuitableParam.nonempty {𝕁 : Set (Order.Ideal (Set α))} (h𝕁 : IsSuitableParam 𝕁) :
    𝕁.Nonempty :=
  let ⟨J₀, hJ₀, _⟩ := h𝕁.exists_min
  ⟨J₀, hJ₀⟩

/-- Restriction-extension property of a suitable parameter `𝕁`: for `J ∈ 𝕁` and `A ∉ J`, some
`I ∈ 𝕁` satisfies `J.restrict A ≤ I`. -/
theorem IsSuitableParam.exists_restrict_le {𝕁 : Set (Order.Ideal (Set α))}
    (h𝕁 : IsSuitableParam 𝕁) {J : Order.Ideal (Set α)} (hJ : J ∈ 𝕁) {A : Set α} (hA : A ∉ J) :
    ∃ I ∈ 𝕁, J.restrict A ≤ I :=
  h𝕁.2.2 J hJ A hA

/-- The unique `≤`-minimum ideal $\min(\mathbb{J})$ of a suitable parameter `𝕁`. -/
noncomputable def IsSuitableParam.minIdeal {𝕁 : Set (Order.Ideal (Set α))}
    (h𝕁 : IsSuitableParam 𝕁) : Order.Ideal (Set α) :=
  h𝕁.exists_min.choose

/-- `h𝕁.minIdeal` belongs to `𝕁`. -/
theorem IsSuitableParam.minIdeal_mem {𝕁 : Set (Order.Ideal (Set α))} (h𝕁 : IsSuitableParam 𝕁) :
    h𝕁.minIdeal ∈ 𝕁 :=
  h𝕁.exists_min.choose_spec.1

/-- `h𝕁.minIdeal` is `≤` every ideal in `𝕁`. -/
theorem IsSuitableParam.minIdeal_le {𝕁 : Set (Order.Ideal (Set α))} (h𝕁 : IsSuitableParam 𝕁)
    {J : Order.Ideal (Set α)} (hJ : J ∈ 𝕁) : h𝕁.minIdeal ≤ J :=
  h𝕁.exists_min.choose_spec.2 J hJ

/-- `h𝕁.minIdeal` is the unique `≤`-least element of `𝕁`. -/
theorem IsSuitableParam.eq_minIdeal_of_forall_le {𝕁 : Set (Order.Ideal (Set α))}
    (h𝕁 : IsSuitableParam 𝕁) {J₀ : Order.Ideal (Set α)} (hJ₀ : J₀ ∈ 𝕁)
    (hle : ∀ J ∈ 𝕁, J₀ ≤ J) : J₀ = h𝕁.minIdeal :=
  le_antisymm (hle h𝕁.minIdeal h𝕁.minIdeal_mem) (h𝕁.minIdeal_le hJ₀)

/-- If `𝕁` is a suitable parameter and `J ∈ 𝕁`, then the upper tail `{I ∈ 𝕁 | J ≤ I}` is also a
suitable parameter (with minimum `J`). -/
theorem IsSuitableParam.tail {𝕁 : Set (Order.Ideal (Set α))} (h𝕁 : IsSuitableParam 𝕁)
    {J : Order.Ideal (Set α)} (hJ : J ∈ 𝕁) :
    IsSuitableParam {I ∈ 𝕁 | J ≤ I} := by
  refine ⟨fun I hI ↦ h𝕁.isFineNormal hI.1, ⟨J, ⟨hJ, le_rfl⟩, fun I hI ↦ hI.2⟩,
    fun I hI A hA ↦ ?_⟩
  obtain ⟨K, hK𝕁, hIK⟩ := h𝕁.exists_restrict_le hI.1 hA
  exact ⟨K, ⟨hK𝕁, hI.2.trans ((I.le_restrict A).trans hIK)⟩, hIK⟩

/-- For any fine normal ideal `J₀`, the collection `{J₀.restrict A | A ∉ J₀}` of all positive
restrictions of `J₀` is a suitable parameter with minimum `J₀` (realizing Galvin's precipitous
game inside $\Game(\mathbb{J})$). -/
theorem IsFineNormal.isSuitableParam_image_restrict {J₀ : Order.Ideal (Set α)}
    (hJ₀ : J₀.IsFineNormal) :
    IsSuitableParam {I : Order.Ideal (Set α) | ∃ A : Set α, A ∉ J₀ ∧ I = J₀.restrict A} := by
  refine ⟨?_, ⟨J₀, ⟨Set.univ, hJ₀.univ_notMem, (J₀.restrict_univ).symm⟩, ?_⟩, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact hJ₀.restrict hA
  · rintro _ ⟨A, _, rfl⟩
    exact J₀.le_restrict A
  · rintro _ ⟨A, _, rfl⟩ B hB
    rw [mem_restrict_iff] at hB
    exact ⟨J₀.restrict (A ∩ B), ⟨A ∩ B, hB, rfl⟩, by rw [restrict_restrict]⟩

/-- The empty family of ideals is never a suitable parameter. -/
theorem not_isSuitableParam_empty : ¬ IsSuitableParam (∅ : Set (Order.Ideal (Set α))) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

end SuitableParam

section SuitableParamClub

/-- On any nonempty well-founded regular cardinal order `α` with `Order.cof α ≠ ℵ₀`, the family of
all fine normal ideals `{J : Order.Ideal (Set α) | J.IsFineNormal}` is a suitable parameter with
minimum `Order.nonstationaryIdeal α hα`. -/
theorem isSuitableParam_setOf_isFineNormal {α : Type*} [LinearOrder α] [WellFoundedLT α]
    [Nonempty α] [IsRegularCardinalOrder α] (hα : Order.cof α ≠ ℵ₀) :
    IsSuitableParam {J : Order.Ideal (Set α) | J.IsFineNormal} :=
  ⟨fun _ hJ ↦ hJ,
    ⟨Order.nonstationaryIdeal α hα, Order.isFineNormal_nonstationaryIdeal hα,
      fun _ hJ ↦ Order.nonstationaryIdeal_le_of_isFineNormal hα hJ⟩,
    fun J hJ A hA ↦ ⟨J.restrict A, hJ.restrict hA, le_rfl⟩⟩

/-- On `(ℵ₁ : Cardinal.{u}).ord.ToType`, the family of all fine normal ideals is a suitable
parameter, with minimum `Order.nonstationaryIdeal`. -/
theorem isSuitableParam_setOf_isFineNormal_aleph_one.{u} :
    IsSuitableParam
      {J : Order.Ideal (Set (ℵ₁ : Cardinal.{u}).ord.ToType) | J.IsFineNormal} :=
  ⟨fun _ hJ ↦ hJ,
    ⟨Order.nonstationaryIdeal (ℵ₁ : Cardinal.{u}).ord.ToType
        Order.cof_aleph_one_ord_toType_ne_aleph0,
      Order.isFineNormal_nonstationaryIdeal_aleph_one,
      fun _ hJ ↦ Order.nonstationaryIdeal_aleph_one_le_of_isFineNormal hJ⟩,
    fun J hJ A hA ↦ ⟨J.restrict A, hJ.restrict hA, le_rfl⟩⟩

end SuitableParamClub

section GameMechanics

variable {α : Type*}

/-- A strategy for Player I (`Empty`) in the weakly precipitous game $\Game(\mathbb{J})$ on `α`,
assigning to each stage `n : ℕ` and history `hist : Fin n → Order.Ideal (Set α)` of Player II's
previous ideal moves `[J₀, …, J_{n-1}]` the next subset `A_n = σ.move n hist ⊆ α`. -/
@[ext]
structure WeaklyPrecipitousStrategy (α : Type*) where
  /-- Player I's move `A_n ⊆ α` at stage `n` given Player II's previous `n` ideal moves. -/
  move : ∀ n : ℕ, (Fin n → Order.Ideal (Set α)) → Set α

/-- The active ideal `J_{k-1}` against which Player I must play a positive set at stage `k` in a
partial play of length `n` starting from `J_{-1} = J_start`: `J_start` when `k = 0`, and
`hist ⟨k - 1, _⟩` when `k > 0`. -/
def prevIdeal (J_start : Order.Ideal (Set α)) {n : ℕ} (hist : Fin n → Order.Ideal (Set α))
    (k : ℕ) (hk : k ≤ n) : Order.Ideal (Set α) :=
  match k with
  | 0 => J_start
  | m + 1 => hist ⟨m, Nat.lt_of_succ_le hk⟩

/-- At stage `0`, `prevIdeal` evaluates to the starting ideal `J_start`. -/
@[simp, grind =]
theorem prevIdeal_zero (J_start : Order.Ideal (Set α)) {n : ℕ}
    (hist : Fin n → Order.Ideal (Set α)) (h0 : 0 ≤ n) :
    prevIdeal J_start hist 0 h0 = J_start := rfl

/-- At stage `m + 1`, `prevIdeal` evaluates to Player II's previous move `hist ⟨m, _⟩`. -/
@[simp, grind =]
theorem prevIdeal_succ (J_start : Order.Ideal (Set α)) {n : ℕ}
    (hist : Fin n → Order.Ideal (Set α)) (m : ℕ) (hm : m + 1 ≤ n) :
    prevIdeal J_start hist (m + 1) hm = hist ⟨m, Nat.lt_of_succ_le hm⟩ := rfl

/-- `prevIdeal` is invariant under extending or truncating the history beyond index `k`. -/
theorem prevIdeal_prefix (J_start : Order.Ideal (Set α)) {m n : ℕ} (hmn : m ≤ n)
    (hist : Fin n → Order.Ideal (Set α)) (k : ℕ) (hk : k ≤ m) :
    prevIdeal J_start (fun j : Fin m ↦ hist ⟨j.val, j.isLt.trans_le hmn⟩) k hk =
      prevIdeal J_start hist k (hk.trans hmn) := by
  cases k <;> rfl

/-- A finite sequence `hist : Fin n → Order.Ideal (Set α)` of Player II moves is a valid partial
play in `𝕁` from `J_start` against `σ` if at every stage `k : Fin n`, `hist k ∈ 𝕁` and `hist k`
extends `(prevIdeal J_start hist k.1 k.2.le).restrict (A_k)`. -/
def IsLegalPartialPlay (𝕁 : Set (Order.Ideal (Set α))) (J_start : Order.Ideal (Set α))
    (σ : WeaklyPrecipitousStrategy α) {n : ℕ} (hist : Fin n → Order.Ideal (Set α)) : Prop :=
  ∀ k : Fin n, hist k ∈ 𝕁 ∧
    (prevIdeal J_start hist k.val k.isLt.le).restrict
      (σ.move k.val (fun j : Fin k.val ↦ hist ⟨j.val, j.isLt.trans k.isLt⟩)) ≤ hist k

/-- Unfolding equation for `Order.Ideal.IsLegalPartialPlay`. -/
theorem isLegalPartialPlay_def (𝕁 : Set (Order.Ideal (Set α))) (J_start : Order.Ideal (Set α))
    (σ : WeaklyPrecipitousStrategy α) {n : ℕ} (hist : Fin n → Order.Ideal (Set α)) :
    IsLegalPartialPlay 𝕁 J_start σ hist =
      (∀ k : Fin n, hist k ∈ 𝕁 ∧
        (prevIdeal J_start hist k.val k.isLt.le).restrict
          (σ.move k.val (fun j : Fin k.val ↦ hist ⟨j.val, j.isLt.trans k.isLt⟩)) ≤ hist k) := rfl

/-- Characterization of `Order.Ideal.IsLegalPartialPlay`. -/
@[simp, grind =]
theorem isLegalPartialPlay_iff {𝕁 : Set (Order.Ideal (Set α))} {J_start : Order.Ideal (Set α)}
    {σ : WeaklyPrecipitousStrategy α} {n : ℕ} {hist : Fin n → Order.Ideal (Set α)} :
    IsLegalPartialPlay 𝕁 J_start σ hist ↔
      ∀ k : Fin n, hist k ∈ 𝕁 ∧
        (prevIdeal J_start hist k.val k.isLt.le).restrict
          (σ.move k.val (fun j : Fin k.val ↦ hist ⟨j.val, j.isLt.trans k.isLt⟩)) ≤ hist k := Iff.rfl

/-- The empty history `Fin 0 → Order.Ideal (Set α)` is vacuously a valid partial play. -/
theorem isLegalPartialPlay_zero (𝕁 : Set (Order.Ideal (Set α))) (J_start : Order.Ideal (Set α))
    (σ : WeaklyPrecipitousStrategy α) (hist : Fin 0 → Order.Ideal (Set α)) :
    IsLegalPartialPlay 𝕁 J_start σ hist :=
  fun k ↦ Fin.elim0 k

/-- Any prefix of a valid partial play is a valid partial play. -/
theorem IsLegalPartialPlay.prefix {𝕁 : Set (Order.Ideal (Set α))} {J_start : Order.Ideal (Set α)}
    {σ : WeaklyPrecipitousStrategy α} {m n : ℕ} (hmn : m ≤ n)
    {hist : Fin n → Order.Ideal (Set α)} (h : IsLegalPartialPlay 𝕁 J_start σ hist) :
    IsLegalPartialPlay 𝕁 J_start σ (fun j : Fin m ↦ hist ⟨j.val, j.isLt.trans_le hmn⟩) := by
  intro k
  rw [prevIdeal_prefix J_start hmn hist k.val k.isLt.le]
  exact h ⟨k.val, k.isLt.trans_le hmn⟩

/-- Appending a single legal Player II move `J_next ∈ 𝕁` with
`(prevIdeal J_start hist n le_rfl).restrict (σ.move n hist) ≤ J_next` to a valid partial play `hist`
of length `n` yields a valid partial play of length `n + 1`. -/
theorem IsLegalPartialPlay.snoc {𝕁 : Set (Order.Ideal (Set α))} {J_start : Order.Ideal (Set α)}
    {σ : WeaklyPrecipitousStrategy α} {n : ℕ} {hist : Fin n → Order.Ideal (Set α)}
    (hhist : IsLegalPartialPlay 𝕁 J_start σ hist) {J_next : Order.Ideal (Set α)}
    (hmem : J_next ∈ 𝕁)
    (hle : (prevIdeal J_start hist n le_rfl).restrict (σ.move n hist) ≤ J_next) :
    IsLegalPartialPlay 𝕁 J_start σ (Fin.snoc hist J_next) := by
  have hinit : (fun j : Fin n ↦ Fin.snoc (α := fun _ ↦ Order.Ideal (Set α))
      hist J_next ⟨j.val, j.isLt.trans_le (Nat.le_succ n)⟩) = hist :=
    funext fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ Order.Ideal (Set α)) J_next hist j
  intro k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp only [Fin.val_last, Fin.snoc_last]
    have hprev := prevIdeal_prefix J_start (Nat.le_succ n)
      (Fin.snoc (α := fun _ ↦ Order.Ideal (Set α)) hist J_next) n le_rfl
    rw [hinit] at hprev
    rw [← hprev, hinit]
    exact ⟨hmem, hle⟩
  · simp only [Fin.val_castSucc, Fin.snoc_castSucc]
    have hprev := prevIdeal_prefix J_start (Nat.le_succ n)
      (Fin.snoc (α := fun _ ↦ Order.Ideal (Set α)) hist J_next) i.val i.isLt.le
    rw [hinit] at hprev
    have hpref : (fun j : Fin i.val ↦
        Fin.snoc (α := fun _ ↦ Order.Ideal (Set α)) hist J_next
          ⟨j.val, j.isLt.trans (i.isLt.trans (Nat.lt_succ_self n))⟩) =
        (fun j : Fin i.val ↦ hist ⟨j.val, j.isLt.trans i.isLt⟩) :=
      funext fun j ↦
        Fin.snoc_castSucc (α :=
            fun _ ↦ Order.Ideal (Set α)) J_next hist ⟨j.val, j.isLt.trans i.isLt⟩
    rw [← hprev, hpref]
    exact hhist i

/-- Every ideal occurring in a valid partial play from `J_start` extends `J_start`, and so does
`prevIdeal J_start hist n le_rfl`. -/
theorem IsLegalPartialPlay.le_prevIdeal {𝕁 : Set (Order.Ideal (Set α))}
    {J_start : Order.Ideal (Set α)} {σ : WeaklyPrecipitousStrategy α} {n : ℕ}
    {hist : Fin n → Order.Ideal (Set α)} (h : IsLegalPartialPlay 𝕁 J_start σ hist) :
    J_start ≤ prevIdeal J_start hist n le_rfl := by
  induction n with
  | zero => exact le_rfl
  | succ m ih =>
    have hm : IsLegalPartialPlay 𝕁 J_start σ
        (fun j : Fin m ↦ hist ⟨j.val, j.isLt.trans_le m.le_succ⟩) :=
      h.prefix m.le_succ
    have hstep := (h ⟨m, Nat.lt_succ_self m⟩).2
    have hprev_eq := prevIdeal_prefix J_start m.le_succ hist m le_rfl
    refine (ih hm).trans ?_
    rw [hprev_eq]
    exact ((prevIdeal J_start hist m m.le_succ).le_restrict _).trans hstep

/-- A Player I strategy `σ` is *valid from `J_start` in `𝕁`* if after every valid partial play
`hist` of length `n`, Player I's chosen move `σ.move n hist` is positive with respect to the active
ideal `prevIdeal J_start hist n le_rfl`. -/
def WeaklyPrecipitousStrategy.IsLegalFrom (σ : WeaklyPrecipitousStrategy α)
    (𝕁 : Set (Order.Ideal (Set α))) (J_start : Order.Ideal (Set α)) : Prop :=
  ∀ (n : ℕ) (hist : Fin n → Order.Ideal (Set α)),
    IsLegalPartialPlay 𝕁 J_start σ hist →
      σ.move n hist ∉ prevIdeal J_start hist n le_rfl

/-- Unfolding equation for `WeaklyPrecipitousStrategy.IsLegalFrom`. -/
theorem WeaklyPrecipitousStrategy.isLegalFrom_def (σ : WeaklyPrecipitousStrategy α)
    (𝕁 : Set (Order.Ideal (Set α))) (J_start : Order.Ideal (Set α)) :
    σ.IsLegalFrom 𝕁 J_start =
      (∀ (n : ℕ) (hist : Fin n → Order.Ideal (Set α)),
        IsLegalPartialPlay 𝕁 J_start σ hist →
          σ.move n hist ∉ prevIdeal J_start hist n le_rfl) := rfl

/-- Characterization of `WeaklyPrecipitousStrategy.IsLegalFrom`. -/
@[simp, grind =]
theorem WeaklyPrecipitousStrategy.isLegalFrom_iff {σ : WeaklyPrecipitousStrategy α}
    {𝕁 : Set (Order.Ideal (Set α))} {J_start : Order.Ideal (Set α)} :
    σ.IsLegalFrom 𝕁 J_start ↔
      ∀ (n : ℕ) (hist : Fin n → Order.Ideal (Set α)),
        IsLegalPartialPlay 𝕁 J_start σ hist →
          σ.move n hist ∉ prevIdeal J_start hist n le_rfl := Iff.rfl

/-- An infinite sequence `Jseq : ℕ → Order.Ideal (Set α)` of Player II moves is a *valid response*
to `σ` in `𝕁` from `J_start` if at every stage `n : ℕ`, `Jseq n ∈ 𝕁` and `Jseq n` extends the
restriction of the previous ideal (`J_start` for `n = 0`, `Jseq (n - 1)` for `n > 0`) to Player I's
move `σ.move n (fun j : Fin n ↦ Jseq j.1)`. -/
def WeaklyPrecipitousStrategy.IsLegalResponse (σ : WeaklyPrecipitousStrategy α)
    (𝕁 : Set (Order.Ideal (Set α))) (J_start : Order.Ideal (Set α))
    (Jseq : ℕ → Order.Ideal (Set α)) : Prop :=
  ∀ n : ℕ, Jseq n ∈ 𝕁 ∧
    (match n with | 0 => J_start | m + 1 => Jseq m).restrict
      (σ.move n (fun j : Fin n ↦ Jseq j.val)) ≤ Jseq n

/-- Unfolding equation for `WeaklyPrecipitousStrategy.IsLegalResponse`. -/
theorem WeaklyPrecipitousStrategy.isLegalResponse_def (σ : WeaklyPrecipitousStrategy α)
    (𝕁 : Set (Order.Ideal (Set α))) (J_start : Order.Ideal (Set α))
    (Jseq : ℕ → Order.Ideal (Set α)) :
    σ.IsLegalResponse 𝕁 J_start Jseq =
      (∀ n : ℕ, Jseq n ∈ 𝕁 ∧
        (match n with | 0 => J_start | m + 1 => Jseq m).restrict
          (σ.move n (fun j : Fin n ↦ Jseq j.val)) ≤ Jseq n) := rfl

/-- Characterization of `WeaklyPrecipitousStrategy.IsLegalResponse`. -/
@[simp, grind =]
theorem WeaklyPrecipitousStrategy.isLegalResponse_iff {σ : WeaklyPrecipitousStrategy α}
    {𝕁 : Set (Order.Ideal (Set α))} {J_start : Order.Ideal (Set α)}
    {Jseq : ℕ → Order.Ideal (Set α)} :
    σ.IsLegalResponse 𝕁 J_start Jseq ↔
      ∀ n : ℕ, Jseq n ∈ 𝕁 ∧
        (match n with | 0 => J_start | m + 1 => Jseq m).restrict
          (σ.move n (fun j : Fin n ↦ Jseq j.val)) ≤ Jseq n := Iff.rfl

/-- Every finite prefix of a valid infinite response `Jseq` is a valid partial play. -/
theorem WeaklyPrecipitousStrategy.IsLegalResponse.isLegalPartialPlay
    {σ : WeaklyPrecipitousStrategy α} {𝕁 : Set (Order.Ideal (Set α))}
    {J_start : Order.Ideal (Set α)} {Jseq : ℕ → Order.Ideal (Set α)}
    (hJseq : σ.IsLegalResponse 𝕁 J_start Jseq) (n : ℕ) :
    IsLegalPartialPlay 𝕁 J_start σ (fun j : Fin n ↦ Jseq j.val) := by
  rintro ⟨k, hk_lt⟩
  have hk := hJseq k
  refine ⟨hk.1, ?_⟩
  cases k with
  | zero => exact hk.2
  | succ m => exact hk.2

/-- Along any valid response `Jseq`, the ideals form a monotone chain `J_start ≤ Jseq 0` and
`Jseq n ≤ Jseq (n + 1)` with Player I's move `A_n` belonging to `(Jseq n).dualFilter`. -/
theorem WeaklyPrecipitousStrategy.IsLegalResponse.move_mem_dualFilter
    {σ : WeaklyPrecipitousStrategy α} {𝕁 : Set (Order.Ideal (Set α))}
    {J_start : Order.Ideal (Set α)} {Jseq : ℕ → Order.Ideal (Set α)}
    (hJseq : σ.IsLegalResponse 𝕁 J_start Jseq) (n : ℕ) :
    σ.move n (fun j : Fin n ↦ Jseq j.val) ∈ (Jseq n).dualFilter := by
  rw [mem_dualFilter_iff]
  exact (hJseq n).2 (compl_mem_restrict _ _)

/-- Along any valid response `Jseq`, `J_start ≤ Jseq n` for every `n : ℕ`. -/
theorem WeaklyPrecipitousStrategy.IsLegalResponse.start_le
    {σ : WeaklyPrecipitousStrategy α} {𝕁 : Set (Order.Ideal (Set α))}
    {J_start : Order.Ideal (Set α)} {Jseq : ℕ → Order.Ideal (Set α)}
    (hJseq : σ.IsLegalResponse 𝕁 J_start Jseq) (n : ℕ) :
    J_start ≤ Jseq n := by
  simpa only [prevIdeal_succ] using (hJseq.isLegalPartialPlay (n + 1)).le_prevIdeal

/-- Along any valid response `Jseq`, `Jseq` is monotone (`m ≤ n → Jseq m ≤ Jseq n`). -/
theorem WeaklyPrecipitousStrategy.IsLegalResponse.monotone
    {σ : WeaklyPrecipitousStrategy α} {𝕁 : Set (Order.Ideal (Set α))}
    {J_start : Order.Ideal (Set α)} {Jseq : ℕ → Order.Ideal (Set α)}
    (hJseq : σ.IsLegalResponse 𝕁 J_start Jseq) : Monotone Jseq := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  exact ((Jseq n).le_restrict _).trans (hJseq (n + 1)).2

/-- Equivalence between `IsLegalResponse` in `𝕁` from `J_start ∈ 𝕁` and `IsLegalResponse` in the
upper tail `{I ∈ 𝕁 | J_start ≤ I}` from `J_start`. -/
theorem WeaklyPrecipitousStrategy.isLegalResponse_tail_iff
    {σ : WeaklyPrecipitousStrategy α} {𝕁 : Set (Order.Ideal (Set α))}
    {J_start : Order.Ideal (Set α)} {Jseq : ℕ → Order.Ideal (Set α)} :
    σ.IsLegalResponse {I ∈ 𝕁 | J_start ≤ I} J_start Jseq ↔
      σ.IsLegalResponse 𝕁 J_start Jseq := by
  refine ⟨fun h n ↦ ⟨(h n).1.1, (h n).2⟩, fun h ↦ ?_⟩
  intro n
  exact ⟨⟨(h n).1, h.start_le n⟩, (h n).2⟩

/-- Equivalence between `IsLegalPartialPlay` in `{I ∈ 𝕁 | J_start ≤ I}` from `J_start` and
`IsLegalPartialPlay` in `𝕁` from `J_start`. -/
theorem isLegalPartialPlay_tail_iff {𝕁 : Set (Order.Ideal (Set α))}
    {J_start : Order.Ideal (Set α)} {σ : WeaklyPrecipitousStrategy α} {n : ℕ}
    {hist : Fin n → Order.Ideal (Set α)} :
    IsLegalPartialPlay {I ∈ 𝕁 | J_start ≤ I} J_start σ hist ↔
      IsLegalPartialPlay 𝕁 J_start σ hist := by
  refine ⟨fun h k ↦ ⟨(h k).1.1, (h k).2⟩, fun h k ↦ ⟨⟨(h k).1, ?_⟩, (h k).2⟩⟩
  have hpref : IsLegalPartialPlay 𝕁 J_start σ
      (fun j : Fin (k.val + 1) ↦ hist ⟨j.val, j.isLt.trans_le k.isLt⟩) := h.prefix k.isLt
  simpa only [prevIdeal_succ] using hpref.le_prevIdeal

/-- Equivalence between `IsLegalFrom` in `{I ∈ 𝕁 | J_start ≤ I}` from `J_start` and `IsLegalFrom`
in `𝕁` from `J_start`. -/
theorem WeaklyPrecipitousStrategy.isLegalFrom_tail_iff
    {σ : WeaklyPrecipitousStrategy α} {𝕁 : Set (Order.Ideal (Set α))}
    {J_start : Order.Ideal (Set α)} :
    σ.IsLegalFrom {I ∈ 𝕁 | J_start ≤ I} J_start ↔ σ.IsLegalFrom 𝕁 J_start := by
  simp only [isLegalFrom_iff, isLegalPartialPlay_tail_iff]

/-- A Player I strategy `σ` is *winning from `J_start` in `𝕁`* if `σ` is valid from `J_start` in
`𝕁` and for every valid infinite response `Jseq`, the intersection of Player I's moves is empty:
`⋂ n : ℕ, σ.move n (fun j : Fin n ↦ Jseq j.1) = ∅`. -/
def WeaklyPrecipitousStrategy.IsWinningFrom (σ : WeaklyPrecipitousStrategy α)
    (𝕁 : Set (Order.Ideal (Set α))) (J_start : Order.Ideal (Set α)) : Prop :=
  σ.IsLegalFrom 𝕁 J_start ∧
    ∀ Jseq : ℕ → Order.Ideal (Set α), σ.IsLegalResponse 𝕁 J_start Jseq →
      (⋂ n : ℕ, σ.move n (fun j : Fin n ↦ Jseq j.val)) = ∅

/-- Unfolding equation for `WeaklyPrecipitousStrategy.IsWinningFrom`. -/
theorem WeaklyPrecipitousStrategy.isWinningFrom_def (σ : WeaklyPrecipitousStrategy α)
    (𝕁 : Set (Order.Ideal (Set α))) (J_start : Order.Ideal (Set α)) :
    σ.IsWinningFrom 𝕁 J_start =
      (σ.IsLegalFrom 𝕁 J_start ∧
        ∀ Jseq : ℕ → Order.Ideal (Set α), σ.IsLegalResponse 𝕁 J_start Jseq →
          (⋂ n : ℕ, σ.move n (fun j : Fin n ↦ Jseq j.val)) = ∅) := rfl

/-- Characterization of `WeaklyPrecipitousStrategy.IsWinningFrom`. -/
@[simp, grind =]
theorem WeaklyPrecipitousStrategy.isWinningFrom_iff {σ : WeaklyPrecipitousStrategy α}
    {𝕁 : Set (Order.Ideal (Set α))} {J_start : Order.Ideal (Set α)} :
    σ.IsWinningFrom 𝕁 J_start ↔
      σ.IsLegalFrom 𝕁 J_start ∧
        ∀ Jseq : ℕ → Order.Ideal (Set α), σ.IsLegalResponse 𝕁 J_start Jseq →
          (⋂ n : ℕ, σ.move n (fun j : Fin n ↦ Jseq j.val)) = ∅ := Iff.rfl

/-- Equivalence between `IsWinningFrom` in `{I ∈ 𝕁 | J_start ≤ I}` from `J_start` and
`IsWinningFrom` in `𝕁` from `J_start`. -/
theorem WeaklyPrecipitousStrategy.isWinningFrom_tail_iff
    {σ : WeaklyPrecipitousStrategy α} {𝕁 : Set (Order.Ideal (Set α))}
    {J_start : Order.Ideal (Set α)} :
    σ.IsWinningFrom {I ∈ 𝕁 | J_start ≤ I} J_start ↔ σ.IsWinningFrom 𝕁 J_start := by
  simp only [isWinningFrom_iff, isLegalFrom_tail_iff, isLegalResponse_tail_iff]

/-- If `σ` is valid from `J_start` in `𝕁` and not winning from `J_start`, then there exists a valid
infinite response `Jseq` against `σ` for which `(⋂ n : ℕ, A_n).Nonempty`. -/
theorem WeaklyPrecipitousStrategy.exists_nonempty_iInter_of_not_isWinningFrom
    {σ : WeaklyPrecipitousStrategy α} {𝕁 : Set (Order.Ideal (Set α))}
    {J_start : Order.Ideal (Set α)} (hvalid : σ.IsLegalFrom 𝕁 J_start)
    (hnotwin : ¬ σ.IsWinningFrom 𝕁 J_start) :
    ∃ Jseq : ℕ → Order.Ideal (Set α), σ.IsLegalResponse 𝕁 J_start Jseq ∧
      (⋂ n : ℕ, σ.move n (fun j : Fin n ↦ Jseq j.val)).Nonempty := by
  rw [isWinningFrom_iff, not_and] at hnotwin
  have hex := hnotwin hvalid
  push Not at hex
  obtain ⟨Jseq, hresp, hne⟩ := hex
  exact ⟨Jseq, hresp, hne⟩

end GameMechanics

section PrecipitousFamilies

variable {α : Type*} [Preorder α]

/-- Non-vacuity of valid responses: in any suitable parameter `𝕁`, every valid Player I strategy
`σ` from `J_start ∈ 𝕁` admits at least one infinite valid response `Jseq`. -/
theorem IsSuitableParam.exists_isLegalResponse {𝕁 : Set (Order.Ideal (Set α))}
    (h𝕁 : IsSuitableParam 𝕁) {J_start : Order.Ideal (Set α)} (hJ_start : J_start ∈ 𝕁)
    {σ : WeaklyPrecipitousStrategy α} (hσ : σ.IsLegalFrom 𝕁 J_start) :
    ∃ Jseq : ℕ → Order.Ideal (Set α), σ.IsLegalResponse 𝕁 J_start Jseq := by
  have hprev_mem : ∀ {n : ℕ} (hist : Fin n → Order.Ideal (Set α)),
      IsLegalPartialPlay 𝕁 J_start σ hist → prevIdeal J_start hist n le_rfl ∈ 𝕁 := by
    intro n hist hhist
    cases n with
    | zero => exact hJ_start
    | succ m => exact (hhist ⟨m, Nat.lt_succ_self m⟩).1
  have hstep : ∀ (n : ℕ) (p : {hist : Fin n → Order.Ideal (Set α) //
      IsLegalPartialPlay 𝕁 J_start σ hist}),
      ∃ I ∈ 𝕁, (prevIdeal J_start p.val n le_rfl).restrict (σ.move n p.val) ≤ I :=
    fun n p ↦ h𝕁.exists_restrict_le (hprev_mem p.val p.property) (hσ n p.val p.property)
  choose nextIdeal hnext_mem hnext_le using hstep
  let build : ∀ n : ℕ, {hist : Fin n → Order.Ideal (Set α) //
      IsLegalPartialPlay 𝕁 J_start σ hist} :=
    Nat.rec ⟨Fin.elim0, isLegalPartialPlay_zero 𝕁 J_start σ Fin.elim0⟩ fun n p ↦
      ⟨Fin.snoc p.val (nextIdeal n p), p.property.snoc (hnext_mem n p) (hnext_le n p)⟩
  have hbuild_prefix : ∀ {m n : ℕ} (hmn : m ≤ n) (j : Fin m),
      (build n).val ⟨j.val, j.isLt.trans_le hmn⟩ = (build m).val j := by
    intro m n hmn
    induction hmn with
    | refl => intro _; rfl
    | @step k hmk ih =>
      intro j
      exact (Fin.snoc_castSucc (α := fun _ ↦ Order.Ideal (Set α))
        (nextIdeal k (build k)) (build k).val ⟨j.val, j.isLt.trans_le hmk⟩).trans (ih j)
  let Jseq : ℕ → Order.Ideal (Set α) := fun n ↦ (build (n + 1)).val (Fin.last n)
  have hJseq_eq : ∀ (n : ℕ) (j : Fin n), Jseq j.val = (build n).val j := by
    intro n j
    dsimp only [Jseq]
    have hp := hbuild_prefix j.isLt (Fin.last j.val)
    exact hp.symm
  refine ⟨Jseq, fun n ↦ ?_⟩
  have hfun : (fun j : Fin n ↦ Jseq j.val) = (build n).val := funext (hJseq_eq n)
  have hlast : Jseq n = nextIdeal n (build n) :=
    Fin.snoc_last (α := fun _ ↦ Order.Ideal (Set α)) (nextIdeal n (build n)) (build n).val
  rw [hfun, hlast]
  refine ⟨hnext_mem n (build n), ?_⟩
  cases n with
  | zero => exact hnext_le 0 (build 0)
  | succ m => exact hnext_le (m + 1) (build (m + 1))

/-- A family `𝕁 : Set (Order.Ideal (Set α))` of ideals on `α` is *weakly precipitous* if `𝕁` is a
suitable parameter and Player I has no winning strategy in $\Game(\mathbb{J})$ starting from
$\min(\mathbb{J})$. -/
def IsWeaklyPrecipitous (𝕁 : Set (Order.Ideal (Set α))) : Prop :=
  IsSuitableParam 𝕁 ∧
    ∀ J₀ ∈ 𝕁, (∀ J ∈ 𝕁, J₀ ≤ J) → ¬ ∃ σ : WeaklyPrecipitousStrategy α, σ.IsWinningFrom 𝕁 J₀

/-- Unfolding equation for `Order.Ideal.IsWeaklyPrecipitous`. -/
theorem isWeaklyPrecipitous_def (𝕁 : Set (Order.Ideal (Set α))) :
    IsWeaklyPrecipitous 𝕁 =
      (IsSuitableParam 𝕁 ∧
        ∀ J₀ ∈ 𝕁, (∀ J ∈ 𝕁, J₀ ≤ J) →
          ¬ ∃ σ : WeaklyPrecipitousStrategy α, σ.IsWinningFrom 𝕁 J₀) := rfl

/-- Characterization of `Order.Ideal.IsWeaklyPrecipitous`. -/
@[simp, grind =]
theorem isWeaklyPrecipitous_iff {𝕁 : Set (Order.Ideal (Set α))} :
    IsWeaklyPrecipitous 𝕁 ↔
      IsSuitableParam 𝕁 ∧
        ∀ J₀ ∈ 𝕁, (∀ J ∈ 𝕁, J₀ ≤ J) →
          ¬ ∃ σ : WeaklyPrecipitousStrategy α, σ.IsWinningFrom 𝕁 J₀ := Iff.rfl

/-- Every weakly precipitous family is a suitable parameter. -/
theorem IsWeaklyPrecipitous.isSuitableParam {𝕁 : Set (Order.Ideal (Set α))}
    (h : IsWeaklyPrecipitous 𝕁) : IsSuitableParam 𝕁 := h.1

/-- In a weakly precipitous parameter `𝕁`, Player I has no winning strategy from `h.1.minIdeal`. -/
theorem IsWeaklyPrecipitous.not_isWinningFrom_minIdeal {𝕁 : Set (Order.Ideal (Set α))}
    (h : IsWeaklyPrecipitous 𝕁) (σ : WeaklyPrecipitousStrategy α) :
    ¬ σ.IsWinningFrom 𝕁 h.1.minIdeal :=
  fun hwin ↦ h.2 h.1.minIdeal h.1.minIdeal_mem (fun _ hJ ↦ h.1.minIdeal_le hJ) ⟨σ, hwin⟩

/-- Against any valid strategy `σ` from `min(𝕁)` in a weakly precipitous parameter `𝕁`, there
exists a valid infinite response `Jseq` with `(⋂ n : ℕ, A_n).Nonempty`. -/
theorem IsWeaklyPrecipitous.exists_nonempty_iInter_of_isLegalFrom {𝕁 : Set (Order.Ideal (Set α))}
    (h : IsWeaklyPrecipitous 𝕁) {J₀ : Order.Ideal (Set α)} (hJ₀ : J₀ ∈ 𝕁)
    (hmin : ∀ J ∈ 𝕁, J₀ ≤ J) {σ : WeaklyPrecipitousStrategy α} (hσ : σ.IsLegalFrom 𝕁 J₀) :
    ∃ Jseq : ℕ → Order.Ideal (Set α), σ.IsLegalResponse 𝕁 J₀ Jseq ∧
      (⋂ n : ℕ, σ.move n (fun j : Fin n ↦ Jseq j.val)).Nonempty :=
  σ.exists_nonempty_iInter_of_not_isWinningFrom hσ fun hwin ↦ h.2 J₀ hJ₀ hmin ⟨σ, hwin⟩

/-- A family `𝕁 : Set (Order.Ideal (Set α))` of ideals on `α` is *everywhere weakly precipitous* if
`𝕁` is a suitable parameter and for every `J ∈ 𝕁`, the upper tail `{I ∈ 𝕁 | J ≤ I}` is weakly
precipitous (equivalently, Player I has no winning strategy in $\Game(\mathbb{J})$ played beyond
any `J ∈ 𝕁`). -/
def IsEverywhereWeaklyPrecipitous (𝕁 : Set (Order.Ideal (Set α))) : Prop :=
  IsSuitableParam 𝕁 ∧ ∀ J ∈ 𝕁, ¬ ∃ σ : WeaklyPrecipitousStrategy α, σ.IsWinningFrom 𝕁 J

/-- Unfolding equation for `Order.Ideal.IsEverywhereWeaklyPrecipitous`. -/
theorem isEverywhereWeaklyPrecipitous_def (𝕁 : Set (Order.Ideal (Set α))) :
    IsEverywhereWeaklyPrecipitous 𝕁 =
      (IsSuitableParam 𝕁 ∧ ∀ J ∈ 𝕁, ¬ ∃ σ : WeaklyPrecipitousStrategy α, σ.IsWinningFrom 𝕁 J) :=
  rfl

/-- Characterization of `Order.Ideal.IsEverywhereWeaklyPrecipitous`. -/
@[simp, grind =]
theorem isEverywhereWeaklyPrecipitous_iff {𝕁 : Set (Order.Ideal (Set α))} :
    IsEverywhereWeaklyPrecipitous 𝕁 ↔
      IsSuitableParam 𝕁 ∧ ∀ J ∈ 𝕁, ¬ ∃ σ : WeaklyPrecipitousStrategy α, σ.IsWinningFrom 𝕁 J :=
  Iff.rfl

/-- Equivalence with Eisworth's tail formulation: `IsEverywhereWeaklyPrecipitous 𝕁` holds if and
only if `𝕁` is a suitable parameter and `{I ∈ 𝕁 | J ≤ I}` is weakly precipitous for all `J ∈ 𝕁`. -/
theorem isEverywhereWeaklyPrecipitous_iff_forall_tail {𝕁 : Set (Order.Ideal (Set α))} :
    IsEverywhereWeaklyPrecipitous 𝕁 ↔
      IsSuitableParam 𝕁 ∧ ∀ J ∈ 𝕁, IsWeaklyPrecipitous {I ∈ 𝕁 | J ≤ I} := by
  refine ⟨fun ⟨h𝕁, hall⟩ ↦ ⟨h𝕁, fun J hJ ↦ ⟨h𝕁.tail hJ, fun J₀ hJ₀ hmin ⟨σ, hwin⟩ ↦ ?_⟩⟩,
    fun ⟨h𝕁, htail⟩ ↦ ⟨h𝕁, fun J hJ ⟨σ, hwin⟩ ↦ ?_⟩⟩
  · have hJ₀_eq : J₀ = J := le_antisymm (hmin J ⟨hJ, le_rfl⟩) hJ₀.2
    subst hJ₀_eq
    exact hall J₀ hJ ⟨σ, WeaklyPrecipitousStrategy.isWinningFrom_tail_iff.mp hwin⟩
  · exact (htail J hJ).2 J ⟨hJ, le_rfl⟩ (fun _ hI ↦ hI.2)
      ⟨σ, WeaklyPrecipitousStrategy.isWinningFrom_tail_iff.mpr hwin⟩

/-- Every everywhere weakly precipitous family is a suitable parameter. -/
theorem IsEverywhereWeaklyPrecipitous.isSuitableParam {𝕁 : Set (Order.Ideal (Set α))}
    (h : IsEverywhereWeaklyPrecipitous 𝕁) : IsSuitableParam 𝕁 := h.1

/-- Every everywhere weakly precipitous family is weakly precipitous. -/
theorem IsEverywhereWeaklyPrecipitous.isWeaklyPrecipitous {𝕁 : Set (Order.Ideal (Set α))}
    (h : IsEverywhereWeaklyPrecipitous 𝕁) : IsWeaklyPrecipitous 𝕁 :=
  ⟨h.1, fun J₀ hJ₀ _ ↦ h.2 J₀ hJ₀⟩

/-- Every upper tail `{I ∈ 𝕁 | J ≤ I}` (`J ∈ 𝕁`) of an everywhere weakly precipitous family `𝕁` is
everywhere weakly precipitous. -/
theorem IsEverywhereWeaklyPrecipitous.tail {𝕁 : Set (Order.Ideal (Set α))}
    (h : IsEverywhereWeaklyPrecipitous 𝕁) {J : Order.Ideal (Set α)} (hJ : J ∈ 𝕁) :
    IsEverywhereWeaklyPrecipitous {I ∈ 𝕁 | J ≤ I} := by
  refine ⟨h.1.tail hJ, fun K hK ⟨σ, hwin⟩ ↦ ?_⟩
  have hsub : {I ∈ {I ∈ 𝕁 | J ≤ I} | K ≤ I} = {I ∈ 𝕁 | K ≤ I} := by
    ext I
    exact ⟨fun ⟨⟨hI𝕁, _⟩, hKI⟩ ↦ ⟨hI𝕁, hKI⟩,
      fun ⟨hI𝕁, hKI⟩ ↦ ⟨⟨hI𝕁, hK.2.trans hKI⟩, hKI⟩⟩
  have hwin' : σ.IsWinningFrom {I ∈ 𝕁 | K ≤ I} K := by
    rw [← WeaklyPrecipitousStrategy.isWinningFrom_tail_iff] at hwin
    rwa [hsub] at hwin
  exact h.2 K hK.1 ⟨σ, WeaklyPrecipitousStrategy.isWinningFrom_tail_iff.mp hwin'⟩

/-- Main counter-play extraction for $\Game(\mathbb{J})$ played beyond `J ∈ 𝕁`: if `𝕁` is
everywhere weakly precipitous and `σ` is a valid Player I strategy from `J ∈ 𝕁`, then there exists
an infinite valid response `Jseq` for which `(⋂ n : ℕ, σ.move n (fun j : Fin n ↦ Jseq j.1))` is
nonempty. -/
theorem IsEverywhereWeaklyPrecipitous.exists_nonempty_iInter_of_isLegalFrom
    {𝕁 : Set (Order.Ideal (Set α))} (h : IsEverywhereWeaklyPrecipitous 𝕁)
    {J : Order.Ideal (Set α)} (hJ : J ∈ 𝕁) {σ : WeaklyPrecipitousStrategy α}
    (hσ : σ.IsLegalFrom 𝕁 J) :
    ∃ Jseq : ℕ → Order.Ideal (Set α), σ.IsLegalResponse 𝕁 J Jseq ∧
      (⋂ n : ℕ, σ.move n (fun j : Fin n ↦ Jseq j.val)).Nonempty :=
  σ.exists_nonempty_iInter_of_not_isWinningFrom hσ fun hwin ↦ h.2 J hJ ⟨σ, hwin⟩

end PrecipitousFamilies

section Witnesses

/-- On any preorder with a top element `⊤`, the singleton parameter
`{Order.Ideal.principal ({(⊤ : α)}ᶜ)}` is everywhere weakly precipitous in ZFC: every positive move
contains `⊤`, so `⊤` belongs to the intersection of any valid play. -/
theorem isEverywhereWeaklyPrecipitous_singleton_principal_compl_top {α : Type*} [Preorder α]
    [OrderTop α] :
    IsEverywhereWeaklyPrecipitous
      ({Order.Ideal.principal ({(⊤ : α)}ᶜ : Set α)} : Set (Order.Ideal (Set α))) := by
  let J₀ : Order.Ideal (Set α) := Order.Ideal.principal ({(⊤ : α)}ᶜ : Set α)
  have htop_mem : ∀ {A : Set α}, A ∉ J₀ → (⊤ : α) ∈ A := fun hA ↦ by
    by_contra hnot
    exact hA (mem_principal.mpr (subset_compl_singleton_iff.mpr hnot))
  have hrest_le : ∀ {A : Set α}, A ∉ J₀ → J₀.restrict A ≤ J₀ := fun hA B hB ↦ by
    rw [mem_restrict_iff, mem_principal, subset_compl_singleton_iff] at hB
    exact mem_principal.mpr (subset_compl_singleton_iff.mpr fun htopB ↦ hB ⟨htop_mem hA, htopB⟩)
  have hsuit : IsSuitableParam ({J₀} : Set (Order.Ideal (Set α))) :=
    ⟨by rintro _ rfl; exact isFineNormal_principal_compl_singleton_top,
      ⟨J₀, rfl, by rintro _ rfl; exact le_rfl⟩,
      by rintro _ rfl A hA; exact ⟨J₀, rfl, hrest_le hA⟩⟩
  refine ⟨hsuit, ?_⟩
  rintro _ rfl ⟨σ, hvalid, hwin⟩
  obtain ⟨Jseq, hresp⟩ := hsuit.exists_isLegalResponse rfl hvalid
  have hJseq_eq : ∀ n, Jseq n = J₀ := fun n ↦ (hresp n).1
  have hempty := hwin Jseq hresp
  have htop_in : (⊤ : α) ∈ ⋂ n : ℕ, σ.move n (fun j : Fin n ↦ Jseq j.val) := by
    refine Set.mem_iInter.mpr fun n ↦ htop_mem ?_
    have hprev_eq : prevIdeal J₀ (fun j : Fin n ↦ Jseq j.val) n le_rfl = J₀ := by
      cases n with
      | zero => rfl
      | succ m => exact hJseq_eq m
    rw [← hprev_eq]
    exact hvalid n (fun j : Fin n ↦ Jseq j.val) (hresp.isLegalPartialPlay n)
  rw [hempty] at htop_in
  exact htop_in

/-- Concrete `[Nontrivial]` infinite linear-order witness of `IsEverywhereWeaklyPrecipitous` in
ZFC: `{Order.Ideal.principal ({(⊤ : WithTop ℕ)}ᶜ)}` on `WithTop ℕ`. -/
theorem isEverywhereWeaklyPrecipitous_withTop_nat :
    IsEverywhereWeaklyPrecipitous
      ({Order.Ideal.principal ({(⊤ : WithTop ℕ)}ᶜ : Set (WithTop ℕ))} :
        Set (Order.Ideal (Set (WithTop ℕ)))) :=
  isEverywhereWeaklyPrecipitous_singleton_principal_compl_top

/-- Concrete `[Nontrivial]` negative witness: the empty parameter on any preorder is not weakly
precipitous. -/
theorem not_isWeaklyPrecipitous_empty {α : Type*} [Preorder α] :
    ¬ IsWeaklyPrecipitous (∅ : Set (Order.Ideal (Set α))) :=
  fun h ↦ not_isSuitableParam_empty h.1

/-- On `(ℵ₁ : Cardinal.{u}).ord.ToType`, the constant `Set.univ` strategy is valid from
`Order.nonstationaryIdeal` in `{J | J.IsFineNormal}`, but is not a winning strategy. -/
theorem isLegalFrom_and_not_isWinningFrom_const_univ_aleph_one.{u} :
    let Ω₁ := (ℵ₁ : Cardinal.{u}).ord.ToType
    let 𝕁 : Set (Order.Ideal (Set Ω₁)) := {J | J.IsFineNormal}
    let NS := Order.nonstationaryIdeal Ω₁ Order.cof_aleph_one_ord_toType_ne_aleph0
    let σ : WeaklyPrecipitousStrategy Ω₁ := ⟨fun _ _ ↦ Set.univ⟩
    σ.IsLegalFrom 𝕁 NS ∧ ¬ σ.IsWinningFrom 𝕁 NS := by
  intro Ω₁ 𝕁 NS σ
  have hNS : NS ∈ 𝕁 := Order.isFineNormal_nonstationaryIdeal_aleph_one
  have hvalid : σ.IsLegalFrom 𝕁 NS := by
    intro n hist hhist
    have hmem : prevIdeal NS hist n le_rfl ∈ 𝕁 := by
      cases n with
      | zero => exact hNS
      | succ m => exact (hhist ⟨m, Nat.lt_succ_self m⟩).1
    exact hmem.univ_notMem
  refine ⟨hvalid, fun ⟨_, hwin⟩ ↦ ?_⟩
  obtain ⟨Jseq, hresp⟩ :=
    isSuitableParam_setOf_isFineNormal_aleph_one.exists_isLegalResponse hNS hvalid
  have hempty := hwin Jseq hresp
  have huniv : (⋂ n : ℕ, σ.move n (fun j : Fin n ↦ Jseq j.val)) = Set.univ := by
    simp [σ]
  rw [huniv] at hempty
  have : Nonempty Ω₁ := by
    by_contra! hemp
    have heq : (Set.univ : Set Ω₁) = ∅ := Set.eq_empty_of_isEmpty Set.univ
    exact hNS.univ_notMem (heq ▸ NS.bot_mem)
  exact Set.univ_nonempty.ne_empty hempty

/-- On any preorder `α`, the constant `∅` strategy is not valid from any ideal `J_start`. -/
theorem not_isLegalFrom_const_empty {α : Type*} (𝕁 : Set (Order.Ideal (Set α)))
    (J_start : Order.Ideal (Set α)) :
    ¬ (⟨fun _ _ ↦ ∅⟩ : WeaklyPrecipitousStrategy α).IsLegalFrom 𝕁 J_start := by
  intro hvalid
  exact hvalid 0 Fin.elim0 (isLegalPartialPlay_zero 𝕁 J_start _ Fin.elim0) J_start.bot_mem

end Witnesses

end Order.Ideal
