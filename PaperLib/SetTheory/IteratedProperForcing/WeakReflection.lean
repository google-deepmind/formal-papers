module

public import PaperLib.SetTheory.IteratedProperForcing.Semiproper

/-!
# Weak Reflection Principle (`WRP`) from the Semiproper Forcing Axiom (`SPFA`)

This module proves Foreman–Magidor–Shelah's weak reflection theorem from `SPFA`: under
`Forcing.SemiproperForcingAxiom`, every stationary family `S` in $[X]^{\le\omega}$ (with an
embedding of $\omega_1$ into $X$) reflects to a subset $W \subseteq X$ of cardinality
$\le \aleph_1$ containing the image of $\omega_1$.

The proof uses a direct semiproper chain forcing `ChainPoset` whose conditions are continuous
$\le\alpha$-chains ($\alpha < \omega_1$) of countable subsets of $X \oplus (\mathrm{List}\ X \to X)$
belonging to the Skolem-closure-saturated reflection family $\widetilde{S}$. Semiproperness of
`ChainPoset` is proved via countable term hulls without metamathematical models, keeping every
carrier strictly in `Type u`.

## Main declarations

- `Forcing.SemiproperForcingAxiom.weakReflection`: under `SPFA`, every stationary subset of
  `Set.CountableSubset X` reflects to a subset `W : Set X` of cardinality at most `ℵ₁` containing
  a prescribed embedded copy of `ω₁`.
-/

@[expose] public section

open scoped Cardinal Ordinal

universe u

namespace Forcing

section WeakReflectionHelpers

/-! ### Ordinal helpers on `Ω₁ := (Cardinal.aleph 1).ord.ToType` -/

private abbrev Ω₁ : Type u := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType

private lemma isSuccLimit_omega_one : Order.IsSuccLimit (Ordinal.omega 1 : Ordinal.{u}) :=
  (Cardinal.ord_aleph 1) ▸ Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)

private lemma zero_lt_omega_one : (0 : Ordinal.{u}) < Ordinal.omega 1 :=
  isSuccLimit_omega_one.bot_lt

private noncomputable def omegaOneEquiv :
    Ω₁.{u} ≃o Set.Iio (Ordinal.omega 1 : Ordinal.{u}) where
  toFun a :=
    ⟨((Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm a).val,
      (Cardinal.ord_aleph 1) ▸
        ((Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm a).property⟩
  invFun x := Ordinal.ToType.mk ⟨x.val, (Cardinal.ord_aleph 1).symm ▸ x.property⟩
  left_inv a := by simp
  right_inv x := by ext; simp
  map_rel_iff' :=
    (Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm.le_iff_le

private noncomputable def zeroΩ : Ω₁.{u} :=
  omegaOneEquiv.symm ⟨0, zero_lt_omega_one⟩

private noncomputable def succΩ (α : Ω₁.{u}) : Ω₁.{u} :=
  omegaOneEquiv.symm
    ⟨Order.succ (omegaOneEquiv α).val, isSuccLimit_omega_one.succ_lt (omegaOneEquiv α).property⟩

private def isLimΩ (α : Ω₁.{u}) : Prop :=
  Order.IsSuccLimit (omegaOneEquiv α).val

private lemma zeroΩ_le (α : Ω₁.{u}) : zeroΩ ≤ α := by
  rw [← omegaOneEquiv.le_iff_le]
  simp only [zeroΩ, OrderIso.apply_symm_apply]
  exact Subtype.coe_le_coe.mp zero_le

private lemma lt_succΩ (α : Ω₁.{u}) : α < succΩ α := by
  rw [← omegaOneEquiv.lt_iff_lt]
  simp only [succΩ, OrderIso.apply_symm_apply]
  exact Subtype.coe_lt_coe.mp (Order.lt_succ (omegaOneEquiv α).val)

private lemma succΩ_le_iff {α β : Ω₁.{u}} : succΩ α ≤ β ↔ α < β := by
  rw [← omegaOneEquiv.le_iff_le, ← omegaOneEquiv.lt_iff_lt]
  simp only [succΩ, OrderIso.apply_symm_apply, ← Subtype.coe_le_coe, ← Subtype.coe_lt_coe]
  exact Order.succ_le_iff

private lemma not_isLimΩ_zero : ¬ isLimΩ (zeroΩ.{u}) := by
  intro h
  have hval : (omegaOneEquiv (zeroΩ.{u})).val = 0 := by simp [zeroΩ]
  exact h.ne_bot hval

private lemma not_isLimΩ_succ (α : Ω₁.{u}) : ¬ isLimΩ (succΩ α) := by
  intro h
  have hval : (omegaOneEquiv (succΩ α)).val = Order.succ (omegaOneEquiv α).val := by simp [succΩ]
  exact Order.not_isSuccLimit_succ (omegaOneEquiv α).val (hval ▸ h)

private lemma isLimΩ_iff {δ : Ω₁.{u}} :
    isLimΩ δ ↔ zeroΩ < δ ∧ ∀ α < δ, succΩ α < δ := by
  constructor
  · intro h
    refine ⟨?_, fun α hα ↦ ?_⟩
    · rw [← omegaOneEquiv.lt_iff_lt]
      simp only [zeroΩ, OrderIso.apply_symm_apply]
      exact Subtype.coe_lt_coe.mp h.bot_lt
    · rw [← omegaOneEquiv.lt_iff_lt]
      simp only [succΩ, OrderIso.apply_symm_apply]
      exact Subtype.coe_lt_coe.mp (h.succ_lt (omegaOneEquiv.lt_iff_lt.mpr hα))
  · rintro ⟨h0, hsucc⟩
    have h0' : (0 : Ordinal.{u}) < (omegaOneEquiv δ).val := by
      have hlt := omegaOneEquiv.lt_iff_lt.mpr h0
      simp only [zeroΩ, OrderIso.apply_symm_apply] at hlt
      exact Subtype.coe_lt_coe.mpr hlt
    refine ⟨not_isMin_of_lt h0', Order.isSuccPrelimit_iff_succ_lt.mpr fun γ hγ ↦ ?_⟩
    let α : Ω₁.{u} := omegaOneEquiv.symm ⟨γ, hγ.trans (omegaOneEquiv δ).property⟩
    have hαδ : α < δ := by
      rw [← omegaOneEquiv.lt_iff_lt]
      simp only [α, OrderIso.apply_symm_apply]
      exact Subtype.coe_lt_coe.mp hγ
    have hlt := omegaOneEquiv.lt_iff_lt.mpr (hsucc α hαδ)
    simp only [succΩ, α, OrderIso.apply_symm_apply] at hlt
    exact Subtype.coe_lt_coe.mpr hlt

private lemma countable_IioΩ (α : Ω₁.{u}) : (Set.Iio α : Set Ω₁.{u}).Countable := by
  have hcnt : (Set.Iio (omegaOneEquiv α).val : Set Ordinal.{u}).Countable :=
    Cardinal.countable_Iio_of_lt_omega_one (omegaOneEquiv α).property
  have hinj : Function.Injective (fun x : Ω₁.{u} ↦ (omegaOneEquiv x).val) :=
    fun _ _ h ↦ omegaOneEquiv.injective (Subtype.ext h)
  exact hcnt.preimage hinj

private noncomputable def iSupΩ (f : ℕ → Ω₁.{u}) : Ω₁.{u} :=
  omegaOneEquiv.symm
    ⟨⨆ n : ℕ, (omegaOneEquiv (f n)).val, Ordinal.iSup_lt_omega_one fun n ↦ (omegaOneEquiv
        (f n)).property⟩

private lemma le_iSupΩ (f : ℕ → Ω₁.{u}) (n : ℕ) : f n ≤ iSupΩ f := by
  rw [← omegaOneEquiv.le_iff_le]
  simp only [iSupΩ, OrderIso.apply_symm_apply]
  exact Subtype.coe_le_coe.mp (Ordinal.le_iSup (fun k ↦ (omegaOneEquiv (f k)).val) n)

private lemma iSupΩ_le {f : ℕ → Ω₁.{u}} {γ : Ω₁.{u}} (h : ∀ n, f n ≤ γ) : iSupΩ f ≤ γ := by
  rw [← omegaOneEquiv.le_iff_le]
  simp only [iSupΩ, OrderIso.apply_symm_apply]
  exact Subtype.coe_le_coe.mp (Ordinal.iSup_le fun n ↦ omegaOneEquiv.le_iff_le.mpr (h n))

private lemma isLUB_range_iSupΩ (f : ℕ → Ω₁.{u}) : IsLUB (Set.range f) (iSupΩ f) :=
  ⟨by rintro _ ⟨n, rfl⟩; exact le_iSupΩ f n,
   fun _ hu ↦ iSupΩ_le fun n ↦ hu (Set.mem_range_self n)⟩

private lemma exists_lt_of_lt_iSupΩ {f : ℕ → Ω₁.{u}} {α : Ω₁.{u}} (h : α < iSupΩ f) :
    ∃ n : ℕ, α < f n := by
  by_contra! hall
  exact h.not_ge (iSupΩ_le hall)

private lemma isLimΩ_of_isLUB_notMem {t : Set Ω₁.{u}} {δ : Ω₁.{u}}
    (htne : t.Nonempty) (hδ : IsLUB t δ) (hδt : δ ∉ t) : isLimΩ δ := by
  rw [isLimΩ_iff]
  obtain ⟨x₀, hx₀⟩ := htne
  have hx₀lt : x₀ < δ := lt_of_le_of_ne (hδ.1 hx₀) fun h ↦ hδt (h ▸ hx₀)
  refine ⟨(zeroΩ_le x₀).trans_lt hx₀lt, fun α hα ↦ ?_⟩
  have hnot_ub : ¬ α ∈ upperBounds t := fun hub ↦ hα.not_ge (hδ.2 hub)
  rw [mem_upperBounds] at hnot_ub
  push Not at hnot_ub
  obtain ⟨x, hxt, hαx⟩ := hnot_ub
  have hxlt : x < δ := lt_of_le_of_ne (hδ.1 hxt) fun h ↦ hδt (h ▸ hxt)
  exact (succΩ_le_iff.mpr hαx).trans_lt hxlt

private lemma isLimΩ_iSupΩ_of_strictMono {f : ℕ → Ω₁.{u}} (hf : StrictMono f) :
    isLimΩ (iSupΩ f) := by
  refine isLimΩ_of_isLUB_notMem (Set.range_nonempty f) (isLUB_range_iSupΩ f) ?_
  rintro ⟨n, hn⟩
  exact (hf (Nat.lt_succ_self n)).not_ge (hn.symm ▸ le_iSupΩ f (n + 1))

private lemma exists_upperBound_countableΩ {A : Set Ω₁.{u}} (hA : A.Countable) :
    ∃ γ : Ω₁.{u}, ∀ α ∈ A, α < γ := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨zeroΩ, fun _ h ↦ False.elim h⟩
  · obtain ⟨e, he⟩ := hA.exists_eq_range hne
    refine ⟨succΩ (iSupΩ e), fun α hα ↦ ?_⟩
    obtain ⟨n, rfl⟩ : α ∈ Set.range e := he ▸ hα
    exact (le_iSupΩ e n).trans_lt (lt_succΩ _)

private lemma exists_cofinal_nat_of_isLUB_notMem {t : Set Ω₁.{u}} {δ : Ω₁.{u}}
    (htne : t.Nonempty) (hδ : IsLUB t δ) (hδt : δ ∉ t) :
    ∃ seq : ℕ → Ω₁.{u}, Monotone seq ∧ (∀ n, seq n ∈ t) ∧
      (∀ n, seq n < δ) ∧ (∀ α < δ, ∃ n, α < seq n) := by
  have ht_sub : t ⊆ Set.Iio δ := fun x hxt ↦ lt_of_le_of_ne (hδ.1 hxt) fun h ↦ hδt (h ▸ hxt)
  obtain ⟨e, he⟩ := ((countable_IioΩ δ).mono ht_sub).exists_eq_range htne
  have he_mem : ∀ n, e n ∈ t := fun n ↦ he.symm ▸ Set.mem_range_self n
  let seq : ℕ → Ω₁.{u} := Nat.rec (e 0) fun n cur ↦ max cur (e (n + 1))
  have hseq_mono : Monotone seq := monotone_nat_of_le_succ fun _ ↦ le_max_left _ _
  have hseq_mem : ∀ n, seq n ∈ t := fun n ↦ by
    induction n with
    | zero => exact he_mem 0
    | succ n ih =>
      rcases le_total (seq n) (e (n + 1)) with hle | hle
      · simpa [seq, max_eq_right hle] using he_mem (n + 1)
      · simpa [seq, max_eq_left hle] using ih
  refine ⟨seq, hseq_mono, hseq_mem, fun n ↦ ht_sub (hseq_mem n), fun α hα ↦ ?_⟩
  have hnot_ub : ¬ α ∈ upperBounds t := fun hub ↦ hα.not_ge (hδ.2 hub)
  rw [mem_upperBounds] at hnot_ub
  push Not at hnot_ub
  obtain ⟨x, hxt, hαx⟩ := hnot_ub
  obtain ⟨n, hn⟩ : x ∈ Set.range e := he ▸ hxt
  cases n with
  | zero => exact ⟨0, show α < e 0 from hn ▸ hαx⟩
  | succ m => exact ⟨m + 1, hαx.trans_le (hn ▸ le_max_right _ _)⟩

private lemma exists_opt_enum {α : Type u} {B : Set α} (hB : B.Countable) :
    ∃ e : ℕ → Option α, (∀ b ∈ B, ∃ n, e n = some b) ∧ (∀ n b, e n = some b → b ∈ B) := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ none, fun _ h ↦ False.elim h, fun _ _ h ↦ by simp at h⟩
  · obtain ⟨f, hf⟩ := hB.exists_eq_range hne
    refine ⟨fun n ↦ some (f n), fun b hb ↦ ?_, fun n b h ↦ ?_⟩
    · obtain ⟨n, rfl⟩ : b ∈ Set.range f := hf ▸ hb
      exact ⟨n, rfl⟩
    · rw [← Option.some.inj h]
      exact hf.symm ▸ Set.mem_range_self n

/-! ### The Skolem-saturated reflection family `S̃` and chain forcing `ChainPoset` -/

private abbrev Carrier (X : Type u) : Type u := X ⊕ (List X → X)

private def projX {X : Type u} (M : Set.CountableSubset (Carrier X)) : Set.CountableSubset X :=
  M.comap Sum.inl Sum.inl_injective

private def projF {X : Type u} (M : Set.CountableSubset (Carrier X)) :
    Set.CountableSubset (List X → X) :=
  M.comap Sum.inr Sum.inr_injective

private def projΩ {X : Type u} (emb : Ω₁.{u} → X)
    (M : Set.CountableSubset (Carrier X)) : Set Ω₁.{u} :=
  {α : Ω₁.{u} | Sum.inl (emb α) ∈ M}

private def IsSkolemClosed {X : Type u} (M : Set.CountableSubset (Carrier X)) : Prop :=
  ∀ f : List X → X, Sum.inr f ∈ M → ∀ xs : List X, (∀ x ∈ xs, Sum.inl x ∈ M) →
    Sum.inl (f xs) ∈ M

private def reflFamily {X : Type u} (emb : Ω₁.{u} → X) (S : Set (Set.CountableSubset X)) :
    Set (Set.CountableSubset (Carrier X)) :=
  {M | IsSkolemClosed M ∧
    ((∃ N : Set.CountableSubset (Carrier X),
        IsSkolemClosed N ∧ M ≤ N ∧ projΩ emb N = projΩ emb M ∧ projX N ∈ S) →
      projX M ∈ S)}

private lemma isCofinal_reflFamily {X : Type u} (emb : Ω₁.{u} → X)
    (S : Set (Set.CountableSubset X)) :
    IsCofinal (reflFamily emb S) := by
  intro M₀
  by_cases hex : ∃ M : Set.CountableSubset (Carrier X),
      M₀ ≤ M ∧ IsSkolemClosed M ∧ projX M ∈ S
  · obtain ⟨M, hle, hcl, hS⟩ := hex
    exact ⟨M, ⟨hcl, fun _ ↦ hS⟩, hle⟩
  · let h : List X → Set.CountableSubset X := fun xs ↦
      ⟨(fun f : List X → X ↦ f xs) '' (projF M₀ : Set (List X → X)),
        (projF M₀).countable'.image fun f ↦ f xs⟩
    let X₁ : Set.CountableSubset X := Set.CountableSubset.skolemClosure h (projX M₀)
    let M₁ : Set.CountableSubset (Carrier X) :=
      X₁.map Sum.inl ⊔ (projF M₀).map Sum.inr
    have hle : M₀ ≤ M₁ := by
      rintro (x | f) hy
      · exact Set.CountableSubset.mem_sup_iff.mpr <| Or.inl <|
          Set.CountableSubset.mem_map_iff.mpr
            ⟨x, Set.CountableSubset.le_skolemClosure h (projX M₀) hy, rfl⟩
      · exact Set.CountableSubset.mem_sup_iff.mpr <| Or.inr <|
          Set.CountableSubset.mem_map_iff.mpr ⟨f, hy, rfl⟩
    have hcl : IsSkolemClosed M₁ := by
      intro f hf xs hxs
      have hf₀ : Sum.inr f ∈ M₀ := by
        rcases Set.CountableSubset.mem_sup_iff.mp hf with hL | hR
        · rcases Set.CountableSubset.mem_map_iff.mp hL with ⟨_, _, hEq⟩
          cases hEq
        · rcases Set.CountableSubset.mem_map_iff.mp hR with ⟨f', hf', hEq⟩
          exact (Sum.inr.inj hEq) ▸ hf'
      have hxs₁ : ∀ x ∈ xs, x ∈ X₁ := fun x hx ↦ by
        rcases Set.CountableSubset.mem_sup_iff.mp (hxs x hx) with hL | hR
        · rcases Set.CountableSubset.mem_map_iff.mp hL with ⟨x', hx', hEq⟩
          exact (Sum.inl.inj hEq) ▸ hx'
        · rcases Set.CountableSubset.mem_map_iff.mp hR with ⟨_, _, hEq⟩
          cases hEq
      have hfx : f xs ∈ X₁ :=
        Set.CountableSubset.skolemClosure_mem_skolemClosedSet h (projX M₀) xs hxs₁
          ⟨f, hf₀, rfl⟩
      exact Set.CountableSubset.mem_sup_iff.mpr <| Or.inl <|
        Set.CountableSubset.mem_map_iff.mpr ⟨f xs, hfx, rfl⟩
    refine ⟨M₁, ⟨hcl, fun ⟨N, hNcl, hM₁N, _, hNS⟩ ↦ ?_⟩, hle⟩
    exact False.elim (hex ⟨N, hle.trans hM₁N, hNcl, hNS⟩)

/-- Conditions of the semiproper chain forcing `ChainPoset emb S`: continuous monotone
`≤ α`-chains (`α < ω₁`) in `reflFamily emb S`. -/
private structure ChainPoset {X : Type u} (emb : Ω₁.{u} → X)
    (S : Set (Set.CountableSubset X)) : Type u where
  top : Ω₁.{u}
  val : Set.Iic top → Set.CountableSubset (Carrier X)
  mono : Monotone val
  cont : ∀ (δ : Set.Iic top), isLimΩ δ.val → ∀ y : Carrier X,
    y ∈ val δ ↔ ∃ (β : Set.Iic top), β < δ ∧ y ∈ val β
  mem : ∀ β : Set.Iic top, val β ∈ reflFamily emb S

private def ChainPoset.topVal {X : Type u} {emb : Ω₁.{u} → X}
    {S : Set (Set.CountableSubset X)} (p : ChainPoset emb S) :
    Set.CountableSubset (Carrier X) :=
  p.val ⟨p.top, Set.mem_Iic.mpr le_rfl⟩

private instance instPreorderChainPoset {X : Type u} (emb : Ω₁.{u} → X)
    (S : Set (Set.CountableSubset X)) : Preorder (ChainPoset emb S) where
  le q p := ∃ h : p.top ≤ q.top,
    ∀ (β : Set.Iic p.top), q.val ⟨β.val, Set.mem_Iic.mpr (β.property.trans h)⟩ = p.val β
  le_refl p := ⟨le_rfl, fun _ ↦ rfl⟩
  le_trans := fun r q p ⟨hqr, hEq_rq⟩ ⟨hpq, hEq_qp⟩ ↦
    ⟨hpq.trans hqr, fun β ↦ (hEq_rq ⟨β.val, Set.mem_Iic.mpr (β.property.trans hpq)⟩).trans
        (hEq_qp β)⟩

private lemma chainPoset_le_iff {X : Type u} {emb : Ω₁.{u} → X}
    {S : Set (Set.CountableSubset X)} {q p : ChainPoset emb S} :
    q ≤ p ↔ ∃ h : p.top ≤ q.top,
      ∀ (β : Set.Iic p.top), q.val ⟨β.val, Set.mem_Iic.mpr (β.property.trans h)⟩ = p.val β :=
  Iff.rfl

private lemma chainPoset_nonempty {X : Type u} (emb : Ω₁.{u} → X)
    (S : Set (Set.CountableSubset X)) : Nonempty (ChainPoset emb S) := by
  obtain ⟨M₀, hM₀, _⟩ := isCofinal_reflFamily emb S ⊥
  refine ⟨⟨zeroΩ, fun _ ↦ M₀, fun _ _ _ ↦ le_rfl, fun δ hlim ↦ ?_, fun _ ↦ hM₀⟩⟩
  have hδ0 : δ.val = zeroΩ := le_antisymm δ.property (zeroΩ_le δ.val)
  exact False.elim (not_isLimΩ_zero (hδ0 ▸ hlim))

private noncomputable def chainExtY {X : Type u} {emb : Ω₁.{u} → X}
    {S : Set (Set.CountableSubset X)} (p : ChainPoset emb S) (y : Carrier X) :
    ChainPoset emb S :=
  let M := Classical.choose (isCofinal_reflFamily emb S
    (p.topVal ⊔ Set.CountableSubset.singleton y))
  { top := succΩ p.top
    val := fun β ↦ by
      classical
      exact if hβ : β.val ≤ p.top then p.val ⟨β.val, Set.mem_Iic.mpr hβ⟩ else M
    mono := fun β₁ β₂ hle ↦ by
      classical
      have hM_le : p.topVal ⊔ Set.CountableSubset.singleton y ≤ M :=
        (Classical.choose_spec (isCofinal_reflFamily emb S
          (p.topVal ⊔ Set.CountableSubset.singleton y))).2
      dsimp only
      split_ifs with h1 h2 h2
      · exact p.mono (Subtype.mk_le_mk.mpr (Subtype.coe_le_coe.mpr hle))
      · exact (p.mono (Subtype.mk_le_mk.mpr h1)).trans (le_sup_left.trans hM_le)
      · exact False.elim (h1 ((Subtype.coe_le_coe.mpr hle).trans h2))
      · exact le_rfl
    cont := fun δ hlim z ↦ by
      classical
      have hδ_le : δ.val ≤ p.top := by
        by_contra hgt
        have hge : succΩ p.top ≤ δ.val := succΩ_le_iff.mpr (lt_of_not_ge hgt)
        have hEq : δ.val = succΩ p.top := le_antisymm (Set.mem_Iic.mp δ.property) hge
        exact not_isLimΩ_succ p.top (hEq ▸ hlim)
      simp only [hδ_le, ↓reduceDIte]
      rw [p.cont ⟨δ.val, Set.mem_Iic.mpr hδ_le⟩ hlim z]
      constructor
      · rintro ⟨β, hβδ, hz⟩
        have hβ : β.val ≤ p.top := Set.mem_Iic.mp β.property
        refine ⟨⟨β.val, Set.mem_Iic.mpr (hβ.trans (lt_succΩ p.top).le)⟩,
          Subtype.coe_lt_coe.mp (Subtype.coe_lt_coe.mpr hβδ), ?_⟩
        simp only [hβ, ↓reduceDIte]
        exact hz
      · rintro ⟨β, hβδ, hz⟩
        have hβ_le : β.val ≤ p.top := (le_of_lt (Subtype.coe_lt_coe.mpr hβδ)).trans hδ_le
        simp only [hβ_le, ↓reduceDIte] at hz
        exact ⟨⟨β.val, Set.mem_Iic.mpr hβ_le⟩, Subtype.mk_lt_mk.mpr
            (Subtype.coe_lt_coe.mpr hβδ), hz⟩
    mem := fun β ↦ by
      classical
      split_ifs with hβ
      · exact p.mem ⟨β.val, Set.mem_Iic.mpr hβ⟩
      · exact (Classical.choose_spec (isCofinal_reflFamily emb S
          (p.topVal ⊔ Set.CountableSubset.singleton y))).1 }

private lemma chainExtY_le {X : Type u} {emb : Ω₁.{u} → X}
    {S : Set (Set.CountableSubset X)} (p : ChainPoset emb S) (y : Carrier X) :
    chainExtY p y ≤ p := by
  rw [chainPoset_le_iff]
  refine ⟨(lt_succΩ p.top).le, fun β ↦ ?_⟩
  have hβ : β.val ≤ p.top := Set.mem_Iic.mp β.property
  simp only [chainExtY, hβ, ↓reduceDIte]

private lemma mem_chainExtY_top {X : Type u} {emb : Ω₁.{u} → X}
    {S : Set (Set.CountableSubset X)} (p : ChainPoset emb S) (y : Carrier X) :
    y ∈ (chainExtY p y).topVal := by
  have hnot : ¬ succΩ p.top ≤ p.top := not_le.mpr (lt_succΩ p.top)
  simp only [ChainPoset.topVal, chainExtY, hnot, ↓reduceDIte]
  exact (Classical.choose_spec
    (isCofinal_reflFamily emb S
      (p.topVal ⊔ Set.CountableSubset.singleton y))).2
    (Set.CountableSubset.mem_sup_iff.mpr (Or.inr (Set.CountableSubset.mem_singleton_iff.mpr rfl)))

private noncomputable def chainExtOrd {X : Type u} {emb : Ω₁.{u} → X}
    {S : Set (Set.CountableSubset X)} (p : ChainPoset emb S) (γ : Ω₁.{u}) :
    ChainPoset emb S :=
  { top := max (succΩ p.top) γ
    val := fun β ↦ by
      classical
      exact if hβ : β.val ≤ p.top then p.val ⟨β.val, Set.mem_Iic.mpr hβ⟩ else p.topVal
    mono := fun β₁ β₂ hle ↦ by
      classical
      dsimp only
      split_ifs with h1 h2 h2
      · exact p.mono (Subtype.mk_le_mk.mpr (Subtype.coe_le_coe.mpr hle))
      · exact p.mono (Subtype.mk_le_mk.mpr h1)
      · exact False.elim (h1 ((Subtype.coe_le_coe.mpr hle).trans h2))
      · exact le_rfl
    cont := fun δ hlim z ↦ by
      classical
      have htop_lt : p.top < max (succΩ p.top) γ :=
        (lt_succΩ p.top).trans_le (le_max_left _ _)
      by_cases hδ : δ.val ≤ p.top
      · simp only [hδ, ↓reduceDIte]
        rw [p.cont ⟨δ.val, Set.mem_Iic.mpr hδ⟩ hlim z]
        constructor
        · rintro ⟨β, hβδ, hz⟩
          have hβ : β.val ≤ p.top := Set.mem_Iic.mp β.property
          refine ⟨⟨β.val, Set.mem_Iic.mpr (hβ.trans htop_lt.le)⟩,
            Subtype.coe_lt_coe.mp (Subtype.coe_lt_coe.mpr hβδ), ?_⟩
          simp only [hβ, ↓reduceDIte]
          exact hz
        · rintro ⟨β, hβδ, hz⟩
          have hβ_le : β.val ≤ p.top := (le_of_lt (Subtype.coe_lt_coe.mpr hβδ)).trans hδ
          simp only [hβ_le, ↓reduceDIte] at hz
          exact ⟨⟨β.val, Set.mem_Iic.mpr hβ_le⟩,
            Subtype.mk_lt_mk.mpr (Subtype.coe_lt_coe.mpr hβδ), hz⟩
      · simp only [hδ, ↓reduceDIte]
        have hp_lt : p.top < δ.val := lt_of_not_ge hδ
        constructor
        · intro hz
          refine ⟨⟨p.top, Set.mem_Iic.mpr htop_lt.le⟩, Subtype.coe_lt_coe.mp hp_lt, ?_⟩
          simp only [le_rfl, ↓reduceDIte]
          exact hz
        · rintro ⟨β, _, hz⟩
          split_ifs at hz with hβ
          · exact p.mono (Subtype.mk_le_mk.mpr hβ) hz
          · exact hz
    mem := fun β ↦ by
      classical
      split_ifs with hβ
      · exact p.mem ⟨β.val, Set.mem_Iic.mpr hβ⟩
      · exact p.mem ⟨p.top, Set.mem_Iic.mpr le_rfl⟩ }

private lemma chainExtOrd_le {X : Type u} {emb : Ω₁.{u} → X}
    {S : Set (Set.CountableSubset X)} (p : ChainPoset emb S) (γ : Ω₁.{u}) :
    chainExtOrd p γ ≤ p := by
  rw [chainPoset_le_iff]
  refine ⟨(lt_succΩ p.top).le.trans (le_max_left _ _), fun β ↦ ?_⟩
  have hβ : β.val ≤ p.top := Set.mem_Iic.mp β.property
  simp only [chainExtOrd, hβ, ↓reduceDIte]

private lemma le_chainExtOrd_top {X : Type u} {emb : Ω₁.{u} → X}
    {S : Set (Set.CountableSubset X)} (p : ChainPoset emb S) (γ : Ω₁.{u}) :
    γ ≤ (chainExtOrd p γ).top :=
  le_max_right _ _

/-! ### Countable term language for semiproperness of `ChainPoset` -/

private inductive SkolemTerm : Type
  | constDefault
  | param (j : ℕ)
  | var (j : ℕ)
  | nil
  | cons (hd tl : SkolemTerm)
  | app (k : ℕ) (args : SkolemTerm)

private def SkolemTerm.encode : SkolemTerm → ℕ
  | .constDefault => Nat.pair 0 0
  | .param j => Nat.pair 1 j
  | .var j => Nat.pair 2 j
  | .nil => Nat.pair 3 0
  | .cons hd tl => Nat.pair 4 (Nat.pair hd.encode tl.encode)
  | .app k args => Nat.pair 5 (Nat.pair k args.encode)

private lemma SkolemTerm.encode_injective : Function.Injective SkolemTerm.encode := by
  intro t₁
  induction t₁ with
  | constDefault =>
    intro t₂ h
    cases t₂ <;> simp only [SkolemTerm.encode, Nat.pair_eq_pair, Nat.reduceEqDiff, false_and] at h
    rfl
  | param j₁ =>
    intro t₂ h
    cases t₂ <;> simp only [SkolemTerm.encode, Nat.pair_eq_pair, Nat.reduceEqDiff,
      false_and, true_and] at h
    exact congrArg SkolemTerm.param h
  | var j₁ =>
    intro t₂ h
    cases t₂ <;> simp only [SkolemTerm.encode, Nat.pair_eq_pair, Nat.reduceEqDiff,
      false_and, true_and] at h
    exact congrArg SkolemTerm.var h
  | nil =>
    intro t₂ h
    cases t₂ <;> simp only [SkolemTerm.encode, Nat.pair_eq_pair, Nat.reduceEqDiff, false_and] at h
    rfl
  | cons hd₁ tl₁ ih₁ ih₂ =>
    intro t₂ h
    cases t₂ <;> simp only [SkolemTerm.encode, Nat.pair_eq_pair, Nat.reduceEqDiff,
      false_and, true_and] at h
    exact congrArg₂ SkolemTerm.cons (ih₁ h.1) (ih₂ h.2)
  | app k₁ a₁ ih =>
    intro t₂ h
    cases t₂ <;> simp only [SkolemTerm.encode, Nat.pair_eq_pair, Nat.reduceEqDiff,
      false_and, true_and] at h
    exact congrArg₂ SkolemTerm.app h.1 (ih h.2)

private instance instCountableSkolemTerm : Countable SkolemTerm :=
  SkolemTerm.encode_injective.countable

private def SkolemTerm.Bounded (na nx : ℕ) : SkolemTerm → Prop
  | .constDefault => True
  | .param j => j < na
  | .var j => j < nx
  | .nil => True
  | .cons hd tl => hd.Bounded na nx ∧ tl.Bounded na nx
  | .app _ args => args.Bounded na nx

private def SkolemTerm.clip (na nx : ℕ) : SkolemTerm → SkolemTerm
  | .constDefault => .constDefault
  | .param j => if j < na then .param j else .constDefault
  | .var j => if j < nx then .var j else .constDefault
  | .nil => .nil
  | .cons hd tl => .cons (hd.clip na nx) (tl.clip na nx)
  | .app k args => .app k (args.clip na nx)

private def SkolemTerm.shift (dp dv : ℕ) : SkolemTerm → SkolemTerm
  | .constDefault => .constDefault
  | .param j => .param (j + dp)
  | .var j => .var (j + dv)
  | .nil => .nil
  | .cons hd tl => .cons (hd.shift dp dv) (tl.shift dp dv)
  | .app k args => .app k (args.shift dp dv)

private lemma SkolemTerm.bounded_clip (na nx : ℕ) (t : SkolemTerm) :
    (t.clip na nx).Bounded na nx := by
  induction t with
  | constDefault | nil => trivial
  | param j => dsimp [clip]; split_ifs with hj <;> simp [Bounded, hj]
  | var j => dsimp [clip]; split_ifs with hj <;> simp [Bounded, hj]
  | cons _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | app _ _ ih => exact ih

section EvalTerm

variable {U X : Type u} (defaultU : U) (inX : X → U) (op : ℕ → List U → U)

private def evalOne : SkolemTerm → List U → List X → U
  | .constDefault, _, _ => defaultU
  | .param j, as, _ => match as[j]? with | some a => a | none => defaultU
  | .var j, _, xs => match xs[j]? with | some x => inX x | none => defaultU
  | .nil, _, _ => defaultU
  | .cons _ _, _, _ => defaultU
  | .app k args, as, xs => op k (evalArgs args as xs)
where
  evalArgs : SkolemTerm → List U → List X → List U
    | .nil, _, _ => []
    | .cons hd tl, as, xs => evalOne hd as xs :: evalArgs tl as xs
    | _, _, _ => []

private lemma evalOne_clip_and_evalArgs_clip (t : SkolemTerm) (as : List U) (xs : List X) :
    evalOne defaultU inX op (t.clip as.length xs.length) as xs = evalOne defaultU inX op t as xs ∧
    evalOne.evalArgs defaultU inX op (t.clip as.length xs.length) as xs =
      evalOne.evalArgs defaultU inX op t as xs := by
  induction t with
  | constDefault | nil => exact ⟨rfl, rfl⟩
  | param j =>
    constructor
    · dsimp [SkolemTerm.clip]
      split_ifs with hj
      · rfl
      · simp [evalOne, List.getElem?_eq_none (not_lt.mp hj)]
    · dsimp [SkolemTerm.clip]; split_ifs <;> rfl
  | var j =>
    constructor
    · dsimp [SkolemTerm.clip]
      split_ifs with hj
      · rfl
      · simp [evalOne, List.getElem?_eq_none (not_lt.mp hj)]
    · dsimp [SkolemTerm.clip]; split_ifs <;> rfl
  | cons hd tl ih₁ ih₂ =>
    exact ⟨rfl, by simp [SkolemTerm.clip, evalOne.evalArgs, ih₁.1, ih₂.2]⟩
  | app k args ih =>
    exact ⟨by simp [SkolemTerm.clip, evalOne, ih.2], rfl⟩

private lemma evalOne_append_left_and_args (t : SkolemTerm) (as₁ as₂ : List U) (xs₁ xs₂ : List X)
    (hb : t.Bounded as₁.length xs₁.length) :
    evalOne defaultU inX op t (as₁ ++ as₂) (xs₁ ++ xs₂) = evalOne defaultU inX op t as₁ xs₁ ∧
    evalOne.evalArgs defaultU inX op t (as₁ ++ as₂) (xs₁ ++ xs₂) =
      evalOne.evalArgs defaultU inX op t as₁ xs₁ := by
  induction t with
  | constDefault | nil => exact ⟨rfl, rfl⟩
  | param j =>
    exact ⟨by simp [evalOne, List.getElem?_append_left hb], rfl⟩
  | var j =>
    exact ⟨by simp [evalOne, List.getElem?_append_left hb], rfl⟩
  | cons hd tl ih₁ ih₂ =>
    exact ⟨rfl, by simp [evalOne.evalArgs, (ih₁ hb.1).1, (ih₂ hb.2).2]⟩
  | app k args ih =>
    exact ⟨by simp [evalOne, (ih hb).2], rfl⟩

private lemma evalOne_shift_append_and_args (t : SkolemTerm) (as₁ as₂ : List U) (xs₁ xs₂ : List X) :
    evalOne defaultU inX op (t.shift as₁.length xs₁.length) (as₁ ++ as₂) (xs₁ ++ xs₂) =
      evalOne defaultU inX op t as₂ xs₂ ∧
    evalOne.evalArgs defaultU inX op (t.shift as₁.length xs₁.length) (as₁ ++ as₂) (xs₁ ++ xs₂) =
      evalOne.evalArgs defaultU inX op t as₂ xs₂ := by
  induction t with
  | constDefault | nil => exact ⟨rfl, rfl⟩
  | param j =>
    have hget : (as₁ ++ as₂)[j + as₁.length]? = as₂[j]? := by
      rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
    exact ⟨by simp [SkolemTerm.shift, evalOne, hget], rfl⟩
  | var j =>
    have hget : (xs₁ ++ xs₂)[j + xs₁.length]? = xs₂[j]? := by
      rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
    exact ⟨by simp [SkolemTerm.shift, evalOne, hget], rfl⟩
  | cons hd tl ih₁ ih₂ =>
    exact ⟨rfl, by simp [SkolemTerm.shift, evalOne.evalArgs, ih₁.1, ih₂.2]⟩
  | app k args ih =>
    exact ⟨by simp [SkolemTerm.shift, evalOne, ih.2], rfl⟩

end EvalTerm

/-! ### Semiproperness of `ChainPoset` -/

private def extractX {I P X : Type u} : List (I ⊕ P ⊕ Carrier X ⊕ Ω₁.{u}) → Option (List X)
  | [] => some []
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl x))) :: rest => (extractX rest).map (x :: ·)
  | _ => none

private lemma extractX_map_inX {I P X : Type u} (xs : List X) :
    extractX (I := I) (P := P) (xs.map fun x ↦ Sum.inr (Sum.inr (Sum.inl (Sum.inl x)))) =
      some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [extractX, ih]

private lemma isSemiproper_chainPoset {X : Type u} (emb : Ω₁.{u} → X)
    (hemb : Function.Injective emb) (S : Set (Set.CountableSubset X)) :
    IsSemiproper (ChainPoset emb S) := by
  classical
  refine ⟨fun I A hA ↦ ?_⟩
  let P := ChainPoset emb S
  let Y := Carrier X
  let U := I ⊕ P ⊕ Y ⊕ Ω₁.{u}
  let inI : I → U := Sum.inl
  let inP : P → U := fun p ↦ Sum.inr (Sum.inl p)
  let inY : Y → U := fun y ↦ Sum.inr (Sum.inr (Sum.inl y))
  let inX : X → U := fun x ↦ inY (Sum.inl x)
  let inF : (List X → X) → U := fun f ↦ inY (Sum.inr f)
  let inΩ : Ω₁.{u} → U := fun α ↦ Sum.inr (Sum.inr (Sum.inr α))
  let defaultX : X := emb zeroΩ
  let defaultU : U := inΩ zeroΩ
  have hinY_inj : Function.Injective inY :=
    Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inl_injective)
  have hdec_ex : ∀ (i : I) (p : P), ∃ p' ≤ p, ∃ ξ : Ω₁.{u}, p' ∈ A i ξ := fun i p ↦ by
    obtain ⟨p', hp'p, hp'mem⟩ := isDense_iff.mp (hA i).2 p
    obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.mp hp'mem
    exact ⟨p', hp'p, ξ, hξ⟩
  let decCond (i : I) (p : P) : P := Classical.choose (hdec_ex i p)
  have hdecCond_le : ∀ i p, decCond i p ≤ p := fun i p ↦ (Classical.choose_spec (hdec_ex i p)).1
  let decOrd (i : I) (p : P) : Ω₁.{u} :=
    Classical.choose (Classical.choose_spec (hdec_ex i p)).2
  have hdec_mem : ∀ i p, decCond i p ∈ A i (decOrd i p) := fun i p ↦
    Classical.choose_spec (Classical.choose_spec (hdec_ex i p)).2
  choose enumTop hEnumTop_cov hEnumTop_mem using fun p : P ↦
    exists_opt_enum p.topVal.countable'
  choose enumIio hEnumIio_cov hEnumIio_mem using fun α : Ω₁.{u} ↦
    exists_opt_enum (countable_IioΩ α)
  let op : ℕ → List U → U
    | 0, [Sum.inl i, Sum.inr (Sum.inl p)] => inP (decCond i p)
    | 1, [Sum.inl i, Sum.inr (Sum.inl p)] => inΩ (decOrd i p)
    | 2, [Sum.inr (Sum.inl p), Sum.inr (Sum.inr (Sum.inl y))] => inP (chainExtY p y)
    | 3, [Sum.inr (Sum.inl p), Sum.inr (Sum.inr (Sum.inr γ))] => inP (chainExtOrd p γ)
    | 4, [Sum.inr (Sum.inl p)] => inΩ p.top
    | 5, [Sum.inr (Sum.inr (Sum.inr α))] => inX (emb α)
    | 6, [Sum.inr (Sum.inr (Sum.inl (Sum.inl x)))] =>
        if h : ∃ α : Ω₁.{u}, emb α = x then inΩ (Classical.choose h) else defaultU
    | 7, [] => inΩ zeroΩ
    | 8, [Sum.inr (Sum.inr (Sum.inr α))] => inΩ (succΩ α)
    | 9, Sum.inr (Sum.inr (Sum.inl (Sum.inr f))) :: rest =>
        match extractX rest with
        | some xs => inX (f xs)
        | none => defaultU
    | n + 10, [Sum.inr (Sum.inl p)] =>
        if n % 2 = 0 then
          match enumTop p (n / 2) with
          | some y => inY y
          | none => defaultU
        else defaultU
    | n + 10, [Sum.inr (Sum.inr (Sum.inr α))] =>
        if n % 2 = 1 then
          match enumIio α (n / 2) with
          | some β => inΩ β
          | none => defaultU
        else defaultU
    | _, _ => defaultU
  let gTerm (t : SkolemTerm) (as : List U) : List X → X := fun xs ↦
    match evalOne defaultU inX op t as xs with
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl x))) => x
    | _ => defaultX
  let 𝒞₁ : Set (Set.CountableSubset U) :=
    ⋂ k : ℕ, Set.CountableSubset.skolemClosedSet
      (fun as ↦ Set.CountableSubset.singleton (op k as))
  let 𝒞₂ : Set (Set.CountableSubset U) :=
    ⋂ t : SkolemTerm, Set.CountableSubset.skolemClosedSet
      (fun as ↦ Set.CountableSubset.singleton (inF (gTerm t as)))
  have h𝒞U_club : Set.CountableSubset.IsClub (𝒞₁ ∩ 𝒞₂) :=
    (Set.CountableSubset.IsClub.iInter_nat fun _ ↦
      Set.CountableSubset.isClub_skolemClosedSet _).inter
      (Set.CountableSubset.IsClub.iInter_countable fun _ ↦
        Set.CountableSubset.isClub_skolemClosedSet _)
  let ι : I ⊕ P ⊕ Ω₁.{u} → U
    | Sum.inl i => inI i
    | Sum.inr (Sum.inl p) => inP p
    | Sum.inr (Sum.inr α) => inΩ α
  have hι_inj : Function.Injective ι := by
    rintro (i₁ | p₁ | α₁) (i₂ | p₂ | α₂) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · cases h
    · exact congrArg (fun p ↦ Sum.inr (Sum.inl p)) (Sum.inl.inj (Sum.inr.inj h))
    · cases h
    · cases h
    · cases h
    · exact congrArg (fun α ↦ Sum.inr (Sum.inr α)) (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h)))
  obtain ⟨𝒟, h𝒟_club, h𝒟_sub⟩ := h𝒞U_club.exists_isClub_subset_image_comap hι_inj
  refine ⟨𝒟, h𝒟_club, fun Z hZ𝒟 p₀ hp₀Z ↦ ?_⟩
  obtain ⟨ℳ, ⟨hℳ₁, hℳ₂⟩, hZ_eq⟩ := h𝒟_sub hZ𝒟
  have hℳ_op : ∀ k : ℕ, ∀ as : List U, (∀ a ∈ as, a ∈ ℳ) → op k as ∈ ℳ := fun k as has ↦
    Set.CountableSubset.singleton_le_iff.mp (Set.mem_iInter.mp hℳ₁ k as has)
  have hℳ_gTerm : ∀ t : SkolemTerm, ∀ as : List U, (∀ a ∈ as, a ∈ ℳ) →
      inF (gTerm t as) ∈ ℳ := fun t as has ↦
    Set.CountableSubset.singleton_le_iff.mp (Set.mem_iInter.mp hℳ₂ t as has)
  have hℳ_closed : ∀ (ℳ₀ : Set.CountableSubset U),
      (∀ k : ℕ, ∀ as : List U, (∀ a ∈ as, a ∈ ℳ₀) → op k as ∈ ℳ₀) →
      IsSkolemClosed (ℳ₀.comap inY hinY_inj) := fun ℳ₀ hclosed f hf xs hxs ↦ by
    have hmem : ∀ a ∈ inF f :: xs.map inX, a ∈ ℳ₀ := fun a ha ↦ by
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hf
      · rcases List.mem_map.mp ha' with ⟨x, hx, rfl⟩
        exact hxs x hx
    have hres := hclosed 9 (inF f :: xs.map inX) hmem
    dsimp only [op, inF, inX, inY] at hres
    rw [extractX_map_inX] at hres
    exact hres
  have hℳ_ord_iff : ∃ δ : Ω₁.{u}, isLimΩ δ ∧ ∀ α : Ω₁.{u}, inΩ α ∈ ℳ ↔ α < δ := by
    let B : Set Ω₁.{u} := {α : Ω₁.{u} | inΩ α ∈ ℳ}
    have hB_cnt : B.Countable := ℳ.countable'.preimage
      (Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inr_injective))
    obtain ⟨γ, hγ⟩ := exists_upperBound_countableΩ hB_cnt
    have hout_ne : {α : Ω₁.{u} | inΩ α ∉ ℳ}.Nonempty :=
      ⟨γ, fun hmem ↦ (hγ γ hmem).false⟩
    let δ : Ω₁.{u} := WellFounded.min wellFounded_lt {α : Ω₁.{u} | inΩ α ∉ ℳ} hout_ne
    have hδ_not : inΩ δ ∉ ℳ := WellFounded.min_mem wellFounded_lt _ hout_ne
    have hlt_mem : ∀ α < δ, inΩ α ∈ ℳ := fun α hα ↦ by
      by_contra hnot
      exact WellFounded.not_lt_min wellFounded_lt {α : Ω₁.{u} | inΩ α ∉ ℳ} hnot hα
    have hmem_lt : ∀ α, inΩ α ∈ ℳ → α < δ := fun α hα ↦ by
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hδα
      · exact hδ_not hα
      · obtain ⟨n, hn⟩ := hEnumIio_cov α δ hδα
        have hstep := hℳ_op (2 * n + 1 + 10) [inΩ α] (by simpa using hα)
        have hmod : (2 * n + 1) % 2 = 1 := by omega
        have hdiv : (2 * n + 1) / 2 = n := by omega
        dsimp only [op, inΩ] at hstep
        simp only [hmod, ↓reduceIte, hdiv, hn] at hstep
        exact hδ_not hstep
    have hδ_lim : isLimΩ δ := by
      rw [isLimΩ_iff]
      refine ⟨hmem_lt zeroΩ (hℳ_op 7 [] (by simp)), fun α hα ↦ hmem_lt (succΩ α) ?_⟩
      simpa [op] using hℳ_op 8 [inΩ α] (by simpa using hlt_mem α hα)
    exact ⟨δ, hδ_lim, fun α ↦ ⟨hmem_lt α, hlt_mem α⟩⟩
  obtain ⟨δ, hδ_lim, hℳ_ord⟩ := hℳ_ord_iff
  have hℳ_projΩ : projΩ emb (ℳ.comap inY hinY_inj) = {α : Ω₁.{u} | inΩ α ∈ ℳ} := by
    ext α
    constructor
    · intro hα
      have hstep := hℳ_op 6 [inX (emb α)] (by simpa [inX, projΩ] using hα)
      have hex : ∃ β : Ω₁.{u}, emb β = emb α := ⟨α, rfl⟩
      have hch : Classical.choose hex = α := hemb (Classical.choose_spec hex)
      dsimp only [op, inX, inY] at hstep
      simp only [hex, ↓reduceDIte, hch] at hstep
      exact hstep
    · intro hα
      simpa [op, inX, projΩ] using hℳ_op 5 [inΩ α] (by simpa using hα)
  have hℳ'_ex : ∃ ℳ' : Set.CountableSubset U,
      ℳ ≤ ℳ' ∧
      (∀ α : Ω₁.{u}, inΩ α ∈ ℳ' ↔ α < δ) ∧
      (∀ k : ℕ, ∀ as : List U, (∀ a ∈ as, a ∈ ℳ') → op k as ∈ ℳ') ∧
      ℳ'.comap inY hinY_inj ∈ reflFamily emb S := by
    by_cases hM_in : ℳ.comap inY hinY_inj ∈ reflFamily emb S
    · exact ⟨ℳ, le_rfl, hℳ_ord, hℳ_op, hM_in⟩
    · have hM_cl : IsSkolemClosed (ℳ.comap inY hinY_inj) := hℳ_closed ℳ hℳ_op
      have hN_ex : ∃ N : Set.CountableSubset Y,
          IsSkolemClosed N ∧ ℳ.comap inY hinY_inj ≤ N ∧
            projΩ emb N = projΩ emb (ℳ.comap inY hinY_inj) ∧ projX N ∈ S := by
        by_contra hno
        exact hM_in ⟨hM_cl, fun hex ↦ False.elim (hno hex)⟩
      obtain ⟨N, hN_cl, hMN, hN_projΩ, hN_S⟩ := hN_ex
      let dom : Set (SkolemTerm × List U × List X) :=
        {p | (∀ a ∈ p.2.1, a ∈ ℳ) ∧ ∀ x ∈ p.2.2, x ∈ projX N}
      have hdom_cnt : dom.Countable := by
        have h1 : (Set.univ : Set SkolemTerm).Countable := Set.countable_univ
        have h2 : {as : List U | ∀ a ∈ as, a ∈ ℳ}.Countable :=
          Set.CountableSubset.countable_tuples_in ℳ
        have h3 : {xs : List X | ∀ x ∈ xs, x ∈ projX N}.Countable :=
          Set.CountableSubset.countable_tuples_in (projX N)
        have hsub : dom ⊆ (Set.univ : Set SkolemTerm) ×ˢ
            ({as : List U | ∀ a ∈ as, a ∈ ℳ} ×ˢ {xs : List X | ∀ x ∈ xs, x ∈ projX N}) :=
          fun _ hp ↦ ⟨trivial, hp.1, hp.2⟩
        exact (h1.prod (h2.prod h3)).mono hsub
      let ℳ' : Set.CountableSubset U :=
        ⟨(fun p : SkolemTerm × List U × List X ↦ evalOne defaultU inX op p.1 p.2.1 p.2.2) '' dom,
          hdom_cnt.image _⟩
      have hℳ_le' : ℳ ≤ ℳ' := fun a ha ↦
        ⟨(.param 0, [a], []), ⟨by simpa using ha, by simp⟩, rfl⟩
      have hℳ'_op : ∀ k : ℕ, ∀ us : List U, (∀ u ∈ us, u ∈ ℳ') → op k us ∈ ℳ' := by
        have hcomb : ∀ us : List U, (∀ u ∈ us, u ∈ ℳ') →
            ∃ args : SkolemTerm, ∃ as : List U, (∀ a ∈ as, a ∈ ℳ) ∧
              ∃ xs : List X, (∀ x ∈ xs, x ∈ projX N) ∧
                evalOne.evalArgs defaultU inX op args as xs = us := by
          intro us
          induction us with
          | nil => intro _; exact ⟨.nil, [], by simp, [], by simp, rfl⟩
          | cons u us' ih =>
            intro hu
            obtain ⟨⟨t₁, as₁, xs₁⟩, ⟨has₁, hxs₁⟩, hu_eq⟩ := hu u List.mem_cons_self
            obtain ⟨args₂, as₂, has₂, xs₂, hxs₂, hus'_eq⟩ :=
              ih fun v hv ↦ hu v (List.mem_cons_of_mem u hv)
            let t₁' := t₁.clip as₁.length xs₁.length
            have ht₁'_eq : evalOne defaultU inX op t₁' as₁ xs₁ = u :=
              (evalOne_clip_and_evalArgs_clip defaultU inX op t₁ as₁ xs₁).1.trans hu_eq
            refine ⟨.cons t₁' (args₂.shift as₁.length xs₁.length),
              as₁ ++ as₂, fun a ha ↦ (List.mem_append.mp ha).elim (has₁ a) (has₂ a),
              xs₁ ++ xs₂, fun x hx ↦ (List.mem_append.mp hx).elim (hxs₁ x) (hxs₂ x), ?_⟩
            dsimp only [evalOne.evalArgs]
            rw [(evalOne_append_left_and_args defaultU inX op t₁' as₁ as₂ xs₁ xs₂
                  (SkolemTerm.bounded_clip _ _ t₁)).1,
                ht₁'_eq,
                (evalOne_shift_append_and_args defaultU inX op args₂ as₁ as₂ xs₁ xs₂).2,
                hus'_eq]
        intro k us hus
        obtain ⟨args, as, has, xs, hxs, hargs⟩ := hcomb us hus
        exact ⟨(.app k args, as, xs), ⟨has, hxs⟩, by simp [evalOne, hargs]⟩
      have hℳ'_projX : projX (ℳ'.comap inY hinY_inj) = projX N := by
        ext x
        constructor
        · rintro ⟨⟨t, as, xs⟩, ⟨has, hxs⟩, heq⟩
          have hg_mem : Sum.inr (gTerm t as) ∈ N := hMN (hℳ_gTerm t as has)
          have hcl_res := hN_cl (gTerm t as) hg_mem xs hxs
          have hval : gTerm t as xs = x := by simp [gTerm, heq, inX, inY]
          exact hval ▸ hcl_res
        · intro hx
          exact ⟨(.var 0, [], [x]), ⟨by simp, by simpa using hx⟩, rfl⟩
      have hℳ'_ord : ∀ α : Ω₁.{u}, inΩ α ∈ ℳ' ↔ α < δ := fun α ↦ by
        rw [← hℳ_ord α]
        refine ⟨fun hα' ↦ ?_, fun hα ↦ hℳ_le' hα⟩
        have hx' : inX (emb α) ∈ ℳ' := by
          simpa [op, inX] using hℳ'_op 5 [inΩ α] (by simpa using hα')
        have hxN : emb α ∈ projX N := hℳ'_projX ▸ hx'
        have hα_proj : α ∈ projΩ emb (ℳ.comap inY hinY_inj) := hN_projΩ ▸ hxN
        rw [hℳ_projΩ] at hα_proj
        exact hα_proj
      have hℳ'_in : ℳ'.comap inY hinY_inj ∈ reflFamily emb S :=
        ⟨hℳ_closed ℳ' hℳ'_op, fun _ ↦ hℳ'_projX ▸ hN_S⟩
      exact ⟨ℳ', hℳ_le', hℳ'_ord, hℳ'_op, hℳ'_in⟩
  obtain ⟨ℳ', hℳ_le', hℳ'_ord, hℳ'_op, hℳ'_in⟩ := hℳ'_ex
  have hp₀_mem' : inP p₀ ∈ ℳ' := hℳ_le' (by
    have hp₀_comap : Sum.inr (Sum.inl p₀) ∈ ℳ.comap ι hι_inj := hZ_eq ▸ hp₀Z
    exact hp₀_comap)
  obtain ⟨eI, heI_cov, heI_mem⟩ := exists_opt_enum
    (ℳ'.countable'.preimage (f := inI) Sum.inl_injective)
  obtain ⟨eY, heY_cov, heY_mem⟩ := exists_opt_enum
    (ℳ'.countable'.preimage (f := inY) hinY_inj)
  obtain ⟨eΩ, heΩ_cov, heΩ_mem⟩ := exists_opt_enum
    (ℳ'.countable'.preimage (f :=
        inΩ) (Sum.inr_injective.comp (Sum.inr_injective.comp Sum.inr_injective)))
  let step : ℕ → P → P := fun n p ↦
    let p₁ := match eI n with | some i => decCond i p | none => p
    let p₂ := match eY n with | some y => chainExtY p₁ y | none => p₁
    match eΩ n with | some α => chainExtOrd p₂ α | none => p₂
  let pseq : ℕ → P := Nat.rec p₀ step
  have hpseq_succ_le : ∀ n : ℕ, pseq (n + 1) ≤ pseq n := fun n ↦ by
    dsimp only [pseq, step]
    set p₁ := match eI n with | some i => decCond i (pseq n) | none => pseq n
    set p₂ := match eY n with | some y => chainExtY p₁ y | none => p₁
    have h1 : p₁ ≤ pseq n := by
      dsimp only [p₁]
      cases eI n <;> [exact le_rfl; exact hdecCond_le _ _]
    have h2 : p₂ ≤ p₁ := by
      dsimp only [p₂]
      cases eY n <;> [exact le_rfl; exact chainExtY_le _ _]
    have h3 : (match eΩ n with | some α => chainExtOrd p₂ α | none => p₂) ≤ p₂ := by
      cases eΩ n <;> [exact le_rfl; exact chainExtOrd_le _ _]
    exact h3.trans (h2.trans h1)
  have hpseq_anti : Antitone pseq := antitone_nat_of_succ_le hpseq_succ_le
  have hpseq_mem' : ∀ n : ℕ, inP (pseq n) ∈ ℳ' := fun n ↦ by
    induction n with
    | zero => exact hp₀_mem'
    | succ n ih =>
      dsimp only [pseq, step]
      have hp₁ : inP (match eI n with | some i => decCond i (pseq n) | none => pseq n) ∈ ℳ' := by
        cases hI : eI n with
        | none => exact ih
        | some i =>
          have hi : inI i ∈ ℳ' := heI_mem n i hI
          simpa [op] using hℳ'_op 0 [inI i, inP (pseq n)] (by simp [hi, ih])
      set p₁ := match eI n with | some i => decCond i (pseq n) | none => pseq n
      have hp₂ : inP (match eY n with | some y => chainExtY p₁ y | none => p₁) ∈ ℳ' := by
        cases hY : eY n with
        | none => exact hp₁
        | some y =>
          have hy : inY y ∈ ℳ' := heY_mem n y hY
          simpa [op] using hℳ'_op 2 [inP p₁, inY y] (by simp [hp₁, hy])
      set p₂ := match eY n with | some y => chainExtY p₁ y | none => p₁
      cases hO : eΩ n with
      | none => exact hp₂
      | some α =>
        have hα : inΩ α ∈ ℳ' := heΩ_mem n α hO
        simpa [op] using hℳ'_op 3 [inP p₂, inΩ α] (by simp [hp₂, hα])
  have hpseq_top_lt : ∀ n : ℕ, (pseq n).top < δ := fun n ↦
    (hℳ'_ord _).mp (by simpa [op] using hℳ'_op 4 [inP (pseq n)] (by simpa using hpseq_mem' n))
  have hpseq_val_sub : ∀ (n : ℕ) (β : Set.Iic (pseq n).top),
      (pseq n).val β ≤ ℳ'.comap inY hinY_inj := fun n β y hy ↦ by
    have hy_top : y ∈ (pseq n).topVal := (pseq n).mono β.property hy
    obtain ⟨m, hm⟩ := hEnumTop_cov (pseq n) y hy_top
    have hstep := hℳ'_op (2 * m + 10) [inP (pseq n)] (by simpa using hpseq_mem' n)
    have hmod : (2 * m) % 2 = 0 := by omega
    have hdiv : (2 * m) / 2 = m := by omega
    dsimp only [op, inP] at hstep
    simp only [hmod, ↓reduceIte, hdiv, hm] at hstep
    exact hstep
  have hpseq_cov_ord : ∀ α : Ω₁.{u}, α < δ → ∃ n : ℕ, α ≤ (pseq n).top := fun α hα ↦ by
    obtain ⟨n, hn⟩ := heΩ_cov α ((hℳ'_ord α).mpr hα)
    refine ⟨n + 1, ?_⟩
    change α ≤ (step n (pseq n)).top
    dsimp only [step]
    rw [hn]
    exact le_chainExtOrd_top _ α
  have hpseq_cov_Y : ∀ y : Y, inY y ∈ ℳ' →
      ∃ n : ℕ, y ∈ (pseq n).topVal := fun y hy ↦ by
    obtain ⟨n, hn⟩ := heY_cov y hy
    refine ⟨n + 1, ?_⟩
    set p₁ := match eI n with | some i => decCond i (pseq n) | none => pseq n
    have hp₂_mem : y ∈ (chainExtY p₁ y).topVal := mem_chainExtY_top p₁ y
    have hle : pseq (n + 1) ≤ chainExtY p₁ y := by
      change step n (pseq n) ≤ chainExtY p₁ y
      dsimp only [step]
      rw [hn]
      cases eΩ n <;> [exact le_rfl; exact chainExtOrd_le _ _]
    obtain ⟨htop_le, hEq⟩ := chainPoset_le_iff.mp hle
    have hval := hEq ⟨(chainExtY p₁ y).top, Set.mem_Iic.mpr le_rfl⟩
    have hy_in : y ∈ (pseq (n + 1)).val ⟨(chainExtY p₁ y).top, Set.mem_Iic.mpr htop_le⟩ :=
      hval.symm ▸ hp₂_mem
    exact (pseq (n + 1)).mono htop_le hy_in
  have hpseq_agree : ∀ (n₁ n₂ : ℕ) (β : Ω₁.{u})
      (h₁ : β ≤ (pseq n₁).top) (h₂ : β ≤ (pseq n₂).top),
      (pseq n₁).val ⟨β, h₁⟩ = (pseq n₂).val ⟨β, h₂⟩ := fun n₁ n₂ β h₁ h₂ ↦ by
    rcases le_total n₁ n₂ with hle | hle
    · obtain ⟨htop, hEq⟩ := chainPoset_le_iff.mp (hpseq_anti hle)
      exact (hEq ⟨β, h₁⟩).symm
    · obtain ⟨htop, hEq⟩ := chainPoset_le_iff.mp (hpseq_anti hle)
      exact hEq ⟨β, h₂⟩
  let qVal : Set.Iic δ → Set.CountableSubset Y := fun β ↦
    if hβ : β.val < δ then
      let n := Classical.choose (hpseq_cov_ord β.val hβ)
      (pseq n).val ⟨β.val, Classical.choose_spec (hpseq_cov_ord β.val hβ)⟩
    else ℳ'.comap inY hinY_inj
  have hqVal_eq : ∀ (n : ℕ) (β : Ω₁.{u}) (hβ : β ≤ (pseq n).top),
      qVal ⟨β, Set.mem_Iic.mpr (hβ.trans (hpseq_top_lt n).le)⟩ = (pseq n).val ⟨β, hβ⟩ :=
    fun n β hβ ↦ by
      have hlt : β < δ := hβ.trans_lt (hpseq_top_lt n)
      dsimp only [qVal]
      simp only [hlt, ↓reduceDIte]
      exact hpseq_agree _ n β _ hβ
  let q : P :=
    { top := δ
      val := qVal
      mono := fun β₁ β₂ hle ↦ by
        by_cases h2 : β₂.val < δ
        · obtain ⟨n, hn⟩ := hpseq_cov_ord β₂.val h2
          have h1 : β₁.val ≤ (pseq n).top := le_trans hle hn
          rw [hqVal_eq n β₁.val h1, hqVal_eq n β₂.val hn]
          exact (pseq n).mono hle
        · have h2_eq : qVal β₂ = ℳ'.comap inY hinY_inj := by simp [qVal, h2]
          rw [h2_eq]
          by_cases h1 : β₁.val < δ
          · obtain ⟨n, hn⟩ := hpseq_cov_ord β₁.val h1
            rw [hqVal_eq n β₁.val hn]
            exact hpseq_val_sub n ⟨β₁.val, hn⟩
          · simp [qVal, h1]
      cont := fun γ hγ_lim y ↦ by
        by_cases hγ : γ.val < δ
        · obtain ⟨n, hn⟩ := hpseq_cov_ord γ.val hγ
          rw [hqVal_eq n γ.val hn, (pseq n).cont ⟨γ.val, hn⟩ hγ_lim y]
          constructor
          · rintro ⟨β, hβγ, hy⟩
            refine ⟨⟨β.val, Set.mem_Iic.mpr (β.property.trans (hpseq_top_lt n).le)⟩, hβγ, ?_⟩
            rw [hqVal_eq n β.val β.property]
            exact hy
          · rintro ⟨β, hβγ, hy⟩
            have hβ_le : β.val ≤ (pseq n).top := (le_of_lt (Subtype.coe_lt_coe.mpr hβγ)).trans hn
            rw [hqVal_eq n β.val hβ_le] at hy
            exact ⟨⟨β.val, Set.mem_Iic.mpr hβ_le⟩,
              Subtype.mk_lt_mk.mpr (Subtype.coe_lt_coe.mpr hβγ), hy⟩
        · have hγ_val : qVal γ = ℳ'.comap inY hinY_inj := by simp [qVal, hγ]
          have hγ_eq : γ.val = δ := le_antisymm γ.property (not_lt.mp hγ)
          rw [hγ_val]
          constructor
          · intro hy
            obtain ⟨n, hn⟩ := hpseq_cov_Y y hy
            refine ⟨⟨(pseq n).top, Set.mem_Iic.mpr (hpseq_top_lt n).le⟩,
              Subtype.coe_lt_coe.mp (hγ_eq.symm ▸ hpseq_top_lt n), ?_⟩
            rw [hqVal_eq n (pseq n).top le_rfl]
            exact hn
          · rintro ⟨β, hβγ, hy⟩
            have hβ_lt : β.val < δ := (Subtype.coe_lt_coe.mpr hβγ).trans_eq hγ_eq
            obtain ⟨n, hn⟩ := hpseq_cov_ord β.val hβ_lt
            rw [hqVal_eq n β.val hn] at hy
            exact hpseq_val_sub n ⟨β.val, hn⟩ hy
      mem := fun β ↦ by
        by_cases hβ : β.val < δ
        · obtain ⟨n, hn⟩ := hpseq_cov_ord β.val hβ
          rw [hqVal_eq n β.val hn]
          exact (pseq n).mem ⟨β.val, hn⟩
        · simp [qVal, hβ, hℳ'_in] }
  have hq_le : ∀ n : ℕ, q ≤ pseq n := fun n ↦
    chainPoset_le_iff.mpr ⟨(hpseq_top_lt n).le, fun β ↦ hqVal_eq n β.val β.property⟩
  refine ⟨q, hq_le 0, fun i hiZ ↦ ?_⟩
  have hi_mem' : inI i ∈ ℳ' := hℳ_le' (by
    have hi_comap : Sum.inl i ∈ ℳ.comap ι hι_inj := hZ_eq ▸ hiZ
    exact hi_comap)
  obtain ⟨n, hn⟩ := heI_cov i hi_mem'
  let ξ : Ω₁.{u} := decOrd i (pseq n)
  have hξ_in' : inΩ ξ ∈ ℳ' := by
    simpa [op, ξ] using hℳ'_op 1 [inI i, inP (pseq n)] (by simp [hi_mem', hpseq_mem' n])
  have hξ_Z : Sum.inr (Sum.inr ξ) ∈ Z := by
    rw [← hZ_eq]
    exact (hℳ_ord ξ).mpr ((hℳ'_ord ξ).mp hξ_in')
  have hq_le_dec : q ≤ decCond i (pseq n) := by
    have h1 : pseq (n + 1) ≤ decCond i (pseq n) := by
      change step n (pseq n) ≤ decCond i (pseq n)
      dsimp only [step]
      rw [hn]
      set p₁ := decCond i (pseq n)
      set p₂ := match eY n with | some y => chainExtY p₁ y | none => p₁
      have h2 : p₂ ≤ p₁ := by
        dsimp only [p₂]
        cases eY n <;> [exact le_rfl; exact chainExtY_le _ _]
      have h3 : (match eΩ n with | some α => chainExtOrd p₂ α | none => p₂) ≤ p₂ := by
        cases eΩ n <;> [exact le_rfl; exact chainExtOrd_le _ _]
      exact h3.trans h2
    exact (hq_le (n + 1)).trans h1
  have hq_mem : q ∈ A i ξ := (hA i).1 ξ hq_le_dec (hdec_mem i (pseq n))
  refine isPredenseBelow_iff.mpr fun r hrq ↦
    ⟨q, Set.mem_iUnion₂.mpr ⟨ξ, hξ_Z, hq_mem⟩, compat_iff.mpr ⟨r, le_rfl, hrq⟩⟩

end WeakReflectionHelpers

/-! ### Weak Reflection Principle from `SPFA` -/

/-- **Weak Reflection Principle (`WRP`) from `SPFA`** (Foreman–Magidor–Shelah 1988):
under `Forcing.SemiproperForcingAxiom`, for every type `X : Type u`, every injective embedding
`emb : (Cardinal.aleph 1).ord.ToType → X`, and every stationary family
`S : Set (Set.CountableSubset X)`, there exists `W : Set X` of cardinality at most `ℵ₁` containing
`Set.range emb` such that the trace of `S` on `Set.CountableSubset W` is stationary. -/
theorem SemiproperForcingAxiom.weakReflection (hspfa : SemiproperForcingAxiom.{u})
    {X : Type u} (emb : (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType → X)
    (hemb : Function.Injective emb)
    {S : Set (Set.CountableSubset X)} (hS : Set.CountableSubset.IsStationary S) :
    ∃ W : Set X, #W ≤ Cardinal.aleph 1 ∧ (∀ α, emb α ∈ W) ∧
      Set.CountableSubset.IsStationary
        {Z : Set.CountableSubset W | Z.map Subtype.val ∈ S} := by
  classical
  let P := ChainPoset emb S
  have hP_ne : Nonempty P := chainPoset_nonempty emb S
  have hP_semi : IsSemiproper P := isSemiproper_chainPoset emb hemb S
  let E : Ω₁.{u} → Set P := fun γ ↦ {p | γ ≤ p.top}
  let D : Ω₁.{u} → Set P := fun γ ↦ {p | Sum.inl (emb γ) ∈ p.topVal}
  let 𝒟 : Set (Set P) := Set.range E ∪ Set.range D
  have h𝒟_dense : ∀ B ∈ 𝒟, IsDense B := by
    rintro B (⟨γ, rfl⟩ | ⟨γ, rfl⟩)
    · exact isDense_iff.mpr fun p ↦ ⟨chainExtOrd p γ, chainExtOrd_le p γ, le_chainExtOrd_top p γ⟩
    · exact isDense_iff.mpr fun p ↦ ⟨chainExtY p (Sum.inl (emb γ)),
        chainExtY_le p (Sum.inl (emb γ)), mem_chainExtY_top p (Sum.inl (emb γ))⟩
  have h𝒟_card : #𝒟 ≤ Cardinal.aleph 1 := by
    have h1 : #(Set.range E) ≤ Cardinal.aleph 1 :=
      (Cardinal.mk_range_le (f := E)).trans_eq (Cardinal.mk_ord_toType _)
    have h2 : #(Set.range D) ≤ Cardinal.aleph 1 :=
      (Cardinal.mk_range_le (f := D)).trans_eq (Cardinal.mk_ord_toType _)
    calc #𝒟 ≤ #(Set.range E) + #(Set.range D) := Cardinal.mk_union_le _ _
      _ ≤ Cardinal.aleph 1 + Cardinal.aleph 1 := add_le_add h1 h2
      _ = Cardinal.aleph 1 := Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 1)
  obtain ⟨G, hG⟩ := semiproperForcingAxiom_iff.mp hspfa P 𝒟 h𝒟_dense h𝒟_card
  have hG_top : ∀ β : Ω₁.{u}, ∃ p ∈ G, β ≤ p.top := fun β ↦ by
    obtain ⟨p, hpE, hpG⟩ := Order.PFilter.isGeneric_iff.mp hG (E β)
      (Or.inl (Set.mem_range_self β))
    exact ⟨p, hpG, hpE⟩
  let M : Ω₁.{u} → Set.CountableSubset (Carrier X) := fun β ↦
    (Classical.choose (hG_top β)).val ⟨β, (Classical.choose_spec (hG_top β)).2⟩
  have hM_eq : ∀ {p : P}, p ∈ G → ∀ (β : Ω₁.{u}) (hβ : β ≤ p.top), M β = p.val ⟨β, hβ⟩ := by
    intro p hpG β hβ
    let q := Classical.choose (hG_top β)
    have hqG : q ∈ G := (Classical.choose_spec (hG_top β)).1
    have hβq : β ≤ q.top := (Classical.choose_spec (hG_top β)).2
    obtain ⟨r, hrp, hrq⟩ := compat_iff.mp (G.compat hpG hqG)
    obtain ⟨hp_le, hp_eq⟩ := chainPoset_le_iff.mp hrp
    obtain ⟨hq_le, hq_eq⟩ := chainPoset_le_iff.mp hrq
    exact (hq_eq ⟨β, hβq⟩).symm.trans (hp_eq ⟨β, hβ⟩)
  have hM_mono : Monotone M := fun β₁ β₂ hle ↦ by
    obtain ⟨p, hpG, hβ₂⟩ := hG_top β₂
    rw [hM_eq hpG β₁ (hle.trans hβ₂), hM_eq hpG β₂ hβ₂]
    exact p.mono hle
  have hM_cont : ∀ δ : Ω₁.{u}, isLimΩ δ → ∀ y : Carrier X,
      y ∈ M δ ↔ ∃ β < δ, y ∈ M β := fun δ hlim y ↦ by
    obtain ⟨p, hpG, hδ⟩ := hG_top δ
    rw [hM_eq hpG δ hδ, p.cont ⟨δ, hδ⟩ hlim y]
    constructor
    · rintro ⟨β, hβδ, hy⟩
      exact ⟨β.val, hβδ, (hM_eq hpG β.val β.property).symm ▸ hy⟩
    · rintro ⟨β, hβδ, hy⟩
      have hβp : β ≤ p.top := (le_of_lt hβδ).trans hδ
      exact ⟨⟨β, hβp⟩, hβδ, (hM_eq hpG β hβp) ▸ hy⟩
  have hM_mem : ∀ β : Ω₁.{u}, M β ∈ reflFamily emb S := fun β ↦ by
    obtain ⟨p, hpG, hβ⟩ := hG_top β
    rw [hM_eq hpG β hβ]
    exact p.mem ⟨β, hβ⟩
  have hM_cov_emb : ∀ γ : Ω₁.{u}, ∃ β : Ω₁.{u}, Sum.inl (emb γ) ∈ M β := fun γ ↦ by
    obtain ⟨p, hpD, hpG⟩ := Order.PFilter.isGeneric_iff.mp hG (D γ)
      (Or.inr (Set.mem_range_self γ))
    exact ⟨p.top, (hM_eq hpG p.top le_rfl).symm ▸ hpD⟩
  let W : Set X := ⋃ β : Ω₁.{u}, (projX (M β) : Set X)
  have hW_card : #W ≤ Cardinal.aleph 1 := by
    have hsum : #W ≤ Cardinal.sum (fun β : Ω₁.{u} ↦ #(projX (M β) : Set X)) :=
      Cardinal.mk_iUnion_le_sum_mk
    have hle : Cardinal.sum (fun β : Ω₁.{u} ↦ #(projX (M β) : Set X)) ≤
        Cardinal.sum (fun _ : Ω₁.{u} ↦ (ℵ₀ : Cardinal.{u})) :=
      Cardinal.sum_le_sum _ _ fun β ↦ Cardinal.le_aleph0_iff_set_countable.mpr (projX
          (M β)).countable'
    calc #W ≤ Cardinal.sum (fun _ : Ω₁.{u} ↦ (ℵ₀ : Cardinal.{u})) := hsum.trans hle
      _ = #Ω₁.{u} * ℵ₀ := by rw [Cardinal.sum_const]; simp
      _ = Cardinal.aleph 1 * ℵ₀ := by rw [Cardinal.mk_ord_toType]
      _ = Cardinal.aleph 1 := Cardinal.mul_eq_left (Cardinal.aleph0_le_aleph 1)
          (Cardinal.aleph0_le_aleph 1) Cardinal.aleph0_ne_zero
  have hW_emb : ∀ α : Ω₁.{u}, emb α ∈ W := fun α ↦ by
    obtain ⟨β, hβ⟩ := hM_cov_emb α
    exact Set.mem_iUnion.mpr ⟨β, hβ⟩
  refine ⟨W, hW_card, hW_emb, ?_⟩
  by_contra hnot
  obtain ⟨𝒞_W, h𝒞_W_club, h𝒞_W_disj⟩ := Set.CountableSubset.not_isStationary_iff.mp hnot
  let Wchain : Ω₁.{u} → Set.CountableSubset W := fun β ↦
    (projX (M β)).comap Subtype.val Subtype.val_injective
  have hWchain_map : ∀ β : Ω₁.{u}, (Wchain β).map Subtype.val = projX (M β) := fun β ↦ by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hx; exact ⟨⟨x, Set.mem_iUnion.mpr ⟨β, hx⟩⟩, hx, rfl⟩
  have hWchain_mono : Monotone Wchain := fun _ _ hle x hx ↦ hM_mono hle hx
  have hWchain_lim : ∀ (δ : Ω₁.{u}) (seq : ℕ → Ω₁.{u}),
      isLimΩ δ → (∀ n, seq n < δ) → (∀ α < δ, ∃ n, α < seq n) →
      Wchain δ = Set.CountableSubset.omegaSup (fun n ↦ Wchain (seq n)) :=
    fun δ seq hlim hlt hcof ↦ by
      ext w
      rw [Set.CountableSubset.mem_omegaSup_iff]
      change Sum.inl w.val ∈ M δ ↔ ∃ n, Sum.inl w.val ∈ M (seq n)
      rw [hM_cont δ hlim (Sum.inl w.val)]
      exact ⟨fun ⟨β, hβδ, hw⟩ ↦ let ⟨n, hn⟩ := hcof β hβδ; ⟨n, hM_mono hn.le hw⟩,
        fun ⟨n, hw⟩ ↦ ⟨seq n, hlt n, hw⟩⟩
  let C₁ : Set Ω₁.{u} := {δ | isLimΩ δ ∧ Wchain δ ∈ 𝒞_W}
  have hC₁_club : IsClub C₁ := by
    refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun t ht htne δ hδ ↦ ?_, fun α₀ ↦ ?_⟩
    · by_cases hδt : δ ∈ t
      · exact ht hδt
      · have hlim : isLimΩ δ := isLimΩ_of_isLUB_notMem htne hδ hδt
        obtain ⟨seq, hseq_mono, hseq_mem, hseq_lt, hseq_cof⟩ :=
          exists_cofinal_nat_of_isLUB_notMem htne hδ hδt
        refine ⟨hlim, ?_⟩
        rw [hWchain_lim δ seq hlim hseq_lt hseq_cof]
        exact h𝒞_W_club.isOmegaChainClosed (fun n ↦ Wchain (seq n))
          (hWchain_mono.comp hseq_mono) fun n ↦ (ht (hseq_mem n)).2
    · have hstep : ∀ β : Ω₁.{u}, ∃ Z ∈ 𝒞_W, ∃ β' : Ω₁.{u},
          β < β' ∧ Wchain β ≤ Z ∧ Z ≤ Wchain β' := fun β ↦ by
        obtain ⟨Z, hZ_mem, hZ_le⟩ := h𝒞_W_club.isCofinal (Wchain β)
        choose idx hidx using fun w : Z ↦ Set.mem_iUnion.mp w.val.property
        have hidx_cnt : (Set.range idx).Countable := Set.countable_range idx
        obtain ⟨γ, hγ⟩ := exists_upperBound_countableΩ hidx_cnt
        let β' : Ω₁.{u} := max (succΩ β) γ
        refine ⟨Z, hZ_mem, β', (lt_succΩ β).trans_le (le_max_left _ _), hZ_le, fun w hw ↦ ?_⟩
        exact hM_mono ((hγ _ (Set.mem_range_self ⟨w, hw⟩)).le.trans (le_max_right _ _))
          (show Sum.inl w.val ∈ M (idx ⟨w, hw⟩) from hidx ⟨w, hw⟩)
      choose Zstep hZ_mem βstep hβ_lt hW_le_Z hZ_le_W using hstep
      let αseq : ℕ → Ω₁.{u} := Nat.rec α₀ fun _ cur ↦ βstep cur
      have hα_strict : StrictMono αseq := strictMono_nat_of_lt_succ fun n ↦ hβ_lt (αseq n)
      let δ : Ω₁.{u} := iSupΩ αseq
      have hδ_lim : isLimΩ δ := isLimΩ_iSupΩ_of_strictMono hα_strict
      have hα_lt : ∀ n, αseq n < δ := fun n ↦
        (hα_strict (Nat.lt_succ_self n)).trans_le (le_iSupΩ αseq (n + 1))
      have hZ_mono : Monotone (fun n ↦ Zstep (αseq n)) :=
        monotone_nat_of_le_succ fun n ↦ (hZ_le_W (αseq n)).trans (hW_le_Z (αseq (n + 1)))
      have hEq : Wchain δ = Set.CountableSubset.omegaSup (fun n ↦ Zstep (αseq n)) := by
        rw [hWchain_lim δ αseq hδ_lim hα_lt fun α hα ↦ exists_lt_of_lt_iSupΩ hα]
        refine le_antisymm ?_ ?_
        · exact Set.CountableSubset.omegaSup_le_iff.mpr fun n ↦
            (hW_le_Z (αseq n)).trans
              (Set.CountableSubset.le_omegaSup (fun k ↦ Zstep (αseq k)) n)
        · exact Set.CountableSubset.omegaSup_le_iff.mpr fun n ↦
            (hZ_le_W (αseq n)).trans
              (Set.CountableSubset.le_omegaSup (fun k ↦ Wchain (αseq k)) (n + 1))
      refine ⟨δ, ⟨hδ_lim, ?_⟩, le_iSupΩ αseq 0⟩
      rw [hEq]
      exact h𝒞_W_club.isOmegaChainClosed (fun n ↦ Zstep (αseq n)) hZ_mono fun n ↦ hZ_mem (αseq n)
  let C₂ : Set Ω₁.{u} := {δ | ∀ α : Ω₁.{u}, Sum.inl (emb α) ∈ M δ ↔ α < δ}
  have hC₂_club : IsClub C₂ := by
    refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun t ht htne δ hδ ↦ ?_, fun α₀ ↦ ?_⟩
    · by_cases hδt : δ ∈ t
      · exact ht hδt
      · have hlim : isLimΩ δ := isLimΩ_of_isLUB_notMem htne hδ hδt
        intro α
        rw [hM_cont δ hlim (Sum.inl (emb α))]
        constructor
        · rintro ⟨β, hβδ, hαβ⟩
          have hnot_ub : ¬ β ∈ upperBounds t := fun hub ↦ hβδ.not_ge (hδ.2 hub)
          rw [mem_upperBounds] at hnot_ub
          push Not at hnot_ub
          obtain ⟨x, hxt, hβx⟩ := hnot_ub
          have hαx : α < x := (ht hxt α).mp (hM_mono hβx.le hαβ)
          exact hαx.trans_le (hδ.1 hxt)
        · intro hαδ
          have hnot_ub : ¬ α ∈ upperBounds t := fun hub ↦ hαδ.not_ge (hδ.2 hub)
          rw [mem_upperBounds] at hnot_ub
          push Not at hnot_ub
          obtain ⟨x, hxt, hαx⟩ := hnot_ub
          exact ⟨x, lt_of_le_of_ne (hδ.1 hxt) fun h ↦ hδt (h ▸ hxt), (ht hxt α).mpr hαx⟩
    · have hstep : ∀ β : Ω₁.{u}, ∃ β' : Ω₁.{u}, β < β' ∧
          (∀ α : Ω₁.{u}, Sum.inl (emb α) ∈ M β → α < β') ∧
          (∀ α ≤ β, Sum.inl (emb α) ∈ M β') := fun β ↦ by
        have h1_cnt : (projΩ emb (M β)).Countable :=
          (M β).countable'.preimage (Sum.inl_injective.comp hemb)
        obtain ⟨γ₁, hγ₁⟩ := exists_upperBound_countableΩ h1_cnt
        choose cov hcov using hM_cov_emb
        have hIic : (Set.Iic β : Set Ω₁.{u}).Countable :=
          (show (Set.Iic β : Set Ω₁.{u}) = insert β (Set.Iio β) by
            ext; simp [le_iff_eq_or_lt]) ▸ (countable_IioΩ β).insert β
        obtain ⟨γ₂, hγ₂⟩ := exists_upperBound_countableΩ (hIic.image cov)
        let β' : Ω₁.{u} := max (succΩ β) (max γ₁ γ₂)
        refine ⟨β', (lt_succΩ β).trans_le (le_max_left _ _),
          fun α hα ↦ (hγ₁ α hα).trans_le ((le_max_left _ _).trans (le_max_right _ _)),
          fun α hαβ ↦ hM_mono
            ((hγ₂ _ (Set.mem_image_of_mem cov hαβ)).le.trans
              ((le_max_right _ _).trans (le_max_right _ _))) (hcov α)⟩
      choose βstep hβ_lt hβ_up hβ_cov using hstep
      let αseq : ℕ → Ω₁.{u} := Nat.rec α₀ fun _ cur ↦ βstep cur
      have hα_strict : StrictMono αseq := strictMono_nat_of_lt_succ fun n ↦ hβ_lt (αseq n)
      let δ : Ω₁.{u} := iSupΩ αseq
      have hδ_lim : isLimΩ δ := isLimΩ_iSupΩ_of_strictMono hα_strict
      refine ⟨δ, fun α ↦ ?_, le_iSupΩ αseq 0⟩
      rw [hM_cont δ hδ_lim (Sum.inl (emb α))]
      constructor
      · rintro ⟨β, hβδ, hαβ⟩
        obtain ⟨n, hn⟩ := exists_lt_of_lt_iSupΩ hβδ
        exact (hβ_up (αseq n) α (hM_mono hn.le hαβ)).trans_le (le_iSupΩ αseq (n + 1))
      · intro hαδ
        obtain ⟨n, hn⟩ := exists_lt_of_lt_iSupΩ hαδ
        exact ⟨αseq (n + 1), (hα_strict (Nat.lt_succ_self (n + 1))).trans_le
          (le_iSupΩ αseq (n + 2)), hβ_cov (αseq n) α hn.le⟩
  have hne_cof : Order.cof Ω₁.{u} ≠ ℵ₀ := Order.cof_aleph_one_ord_toType_ne_aleph0
  obtain ⟨C, hC_sub, hC_club⟩ := Order.mem_clubFilter_iff.mp
    (Filter.inter_mem (hC₁_club.mem_clubFilter (hα := hne_cof))
      (hC₂_club.mem_clubFilter (hα := hne_cof)))
  let 𝒞_C : Set (Set.CountableSubset X) :=
    {Z | ∃ δ ∈ C, ∀ α : Ω₁.{u}, emb α ∈ Z ↔ α < δ}
  have h𝒞_C_club : Set.CountableSubset.IsClub 𝒞_C := by
    refine ⟨fun f hf_mono hf_mem ↦ ?_, fun Z₀ ↦ ?_⟩
    · choose δseq hδ_mem hδ_iff using hf_mem
      have hδ_mono : Monotone δseq := fun m n hmn ↦ by
        by_contra hlt
        have hlt' : δseq n < δseq m := lt_of_not_ge hlt
        have hmem_m : emb (δseq n) ∈ f m := (hδ_iff m (δseq n)).mpr hlt'
        exact lt_irrefl (δseq n) ((hδ_iff n (δseq n)).mp (hf_mono hmn hmem_m))
      let δsup : Ω₁.{u} := iSupΩ δseq
      have hδsup_mem : δsup ∈ C :=
        (dirSupClosed_iff_of_linearOrder.mp hC_club.dirSupClosed)
          (by rintro _ ⟨n, rfl⟩; exact hδ_mem n)
          (Set.range_nonempty δseq) (isLUB_range_iSupΩ δseq)
      refine ⟨δsup, hδsup_mem, fun α ↦ ?_⟩
      rw [Set.CountableSubset.mem_omegaSup_iff]
      simp_rw [hδ_iff]
      exact ⟨fun ⟨n, hn⟩ ↦ hn.trans_le (le_iSupΩ δseq n), fun h ↦ exists_lt_of_lt_iSupΩ h⟩
    · have hpre_cnt : (emb ⁻¹' (Z₀ : Set X)).Countable := Z₀.countable'.preimage hemb
      obtain ⟨γ, hγ⟩ := exists_upperBound_countableΩ hpre_cnt
      obtain ⟨δ, hδC, hγδ⟩ := hC_club.isCofinal γ
      let Z : Set.CountableSubset X :=
        Z₀ ⊔ ⟨emb '' Set.Iio δ, (countable_IioΩ δ).image emb⟩
      refine ⟨Z, ⟨δ, hδC, fun α ↦ ?_⟩, le_sup_left⟩
      rw [Set.CountableSubset.mem_sup_iff, Set.CountableSubset.mem_mk]
      constructor
      · rintro (hα₀ | ⟨β, hβδ, hEq⟩)
        · exact (hγ α hα₀).trans_le hγδ
        · exact (hemb hEq) ▸ hβδ
      · intro hαδ
        exact Or.inr ⟨α, hαδ, rfl⟩
  let ℬ : Ω₁.{u} → Set (Set.CountableSubset X) := fun β ↦
    Set.Ici (projX (M β)) ∩
      ⋂ f : projF (M β),
        Set.CountableSubset.skolemClosedSet
          (fun xs ↦ Set.CountableSubset.singleton (f.val xs))
  have hℬ_club : ∀ β : Ω₁.{u}, Set.CountableSubset.IsClub (ℬ β) := fun β ↦
    (Set.CountableSubset.isClub_Ici (projX (M β))).inter
      (Set.CountableSubset.IsClub.iInter_countable fun _ ↦
        Set.CountableSubset.isClub_skolemClosedSet _)
  let 𝒟_diag : Set (Set.CountableSubset X) :=
    Set.CountableSubset.diagInter fun x : X ↦
      if h : ∃ β : Ω₁.{u}, emb β = x then ℬ (Classical.choose h) else Set.univ
  have h𝒟_diag_club : Set.CountableSubset.IsClub 𝒟_diag :=
    Set.CountableSubset.IsClub.diagInter fun x ↦ by
      split_ifs with h
      · exact hℬ_club (Classical.choose h)
      · exact Set.CountableSubset.IsClub.univ
  obtain ⟨Z, hZS, hZ_C, hZ_diag⟩ := hS (𝒞_C ∩ 𝒟_diag) (h𝒞_C_club.inter h𝒟_diag_club)
  obtain ⟨δ, hδC, hZ_emb⟩ := hZ_C
  have hδ₁ : δ ∈ C₁ := (hC_sub hδC).1
  have hδ₂ : δ ∈ C₂ := (hC_sub hδC).2
  have hMδ_notS : projX (M δ) ∉ S := fun hmem ↦
    Set.disjoint_left.mp h𝒞_W_disj (by simpa [hWchain_map δ] using hmem) hδ₁.2
  have hZ_mem_ℬ : ∀ β < δ, Z ∈ ℬ β := fun β hβδ ↦ by
    have hmem : emb β ∈ Z := (hZ_emb β).mpr hβδ
    have hstep := hZ_diag (emb β) hmem
    have hex : ∃ γ : Ω₁.{u}, emb γ = emb β := ⟨β, rfl⟩
    have hch : Classical.choose hex = β := hemb (Classical.choose_spec hex)
    simpa [hex, hch] using hstep
  let N : Set.CountableSubset (Carrier X) :=
    Z.map Sum.inl ⊔ (projF (M δ)).map Sum.inr
  have hN_projX : projX N = Z := by
    ext x
    constructor
    · intro hx
      rcases Set.CountableSubset.mem_sup_iff.mp hx with hL | hR
      · rcases Set.CountableSubset.mem_map_iff.mp hL with ⟨x', hx', hEq⟩
        exact (Sum.inl.inj hEq) ▸ hx'
      · rcases Set.CountableSubset.mem_map_iff.mp hR with ⟨_, _, hEq⟩
        cases hEq
    · intro hx
      exact Set.CountableSubset.mem_sup_iff.mpr <| Or.inl <|
        Set.CountableSubset.mem_map_iff.mpr ⟨x, hx, rfl⟩
  have hN_projΩ : projΩ emb N = projΩ emb (M δ) := by
    ext α
    change Sum.inl (emb α) ∈ N ↔ Sum.inl (emb α) ∈ M δ
    have hL : Sum.inl (emb α) ∈ N ↔ emb α ∈ Z := by
      change emb α ∈ projX N ↔ emb α ∈ Z
      rw [hN_projX]
    rw [hL, hZ_emb α, hδ₂ α]
  have hMδ_le_N : M δ ≤ N := by
    rintro (x | f) hy
    · obtain ⟨β, hβδ, hxβ⟩ := (hM_cont δ hδ₁.1 (Sum.inl x)).mp hy
      have hxZ : x ∈ Z := (hZ_mem_ℬ β hβδ).1 hxβ
      exact Set.CountableSubset.mem_sup_iff.mpr <| Or.inl <|
        Set.CountableSubset.mem_map_iff.mpr ⟨x, hxZ, rfl⟩
    · exact Set.CountableSubset.mem_sup_iff.mpr <| Or.inr <|
        Set.CountableSubset.mem_map_iff.mpr ⟨f, hy, rfl⟩
  have hN_cl : IsSkolemClosed N := by
    intro f hf xs hxs
    have hfδ : Sum.inr f ∈ M δ := by
      rcases Set.CountableSubset.mem_sup_iff.mp hf with hL | hR
      · rcases Set.CountableSubset.mem_map_iff.mp hL with ⟨_, _, hEq⟩
        cases hEq
      · rcases Set.CountableSubset.mem_map_iff.mp hR with ⟨f', hf', hEq⟩
        exact (Sum.inr.inj hEq) ▸ hf'
    obtain ⟨β, hβδ, hfβ⟩ := (hM_cont δ hδ₁.1 (Sum.inr f)).mp hfδ
    have hxsZ : ∀ x ∈ xs, x ∈ Z := fun x hx ↦ by
      have hx' : x ∈ projX N := hxs x hx
      rwa [hN_projX] at hx'
    have hfxZ : f xs ∈ Z :=
      Set.CountableSubset.singleton_le_iff.mp
        (Set.mem_iInter.mp (hZ_mem_ℬ β hβδ).2 ⟨f, hfβ⟩ xs hxsZ)
    exact Set.CountableSubset.mem_sup_iff.mpr <| Or.inl <|
      Set.CountableSubset.mem_map_iff.mpr ⟨f xs, hfxZ, rfl⟩
  exact hMδ_notS ((hM_mem δ).2 ⟨N, hN_cl, hMδ_le_N, hN_projΩ, hN_projX ▸ hZS⟩)

end Forcing
