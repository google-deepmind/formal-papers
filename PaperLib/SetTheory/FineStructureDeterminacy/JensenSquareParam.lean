module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquareLift

@[expose] public section

/-!
# Branch 2A Canonical Parameter, Tower Reflection, and Peeling Coherence

This file provides the parameter, reflection, and coherence infrastructure for Branch 2A
($\alpha < \rho_n$, `IsSuccLimit ρ_n`) of Jensen's $\Box_\kappa$ construction in $L$:

1. **Canonical Branch 2A Parameter (`IsBranch2AParam`, `branch2AParam`)**: lexicographically least
   strictly decreasing parameter list `p ⊆ ω * ρ` generating `jensen ρ` over `ordSeg α`, together
   with its exact reflection `branch2AParam_eq_of_emb`.
2. **Branch 2A Tower Reflection (`branch2A_reflection`)**: collapsing a cofinal
   `H ≺_{Σ₁} ⟨jensen τLam, A_n ∩ jensen τLam⟩` (`τLam ≤ ρ`) with `H ∩ α = α₀` and lifting along
   `reductTower` to recover `singLevel α₀ = β₀`, `singReductOf β₀ α₀ = n`, `α₀ < ρ₀`, and
   `IsSuccLimit ρ₀`.
3. **Descent and Peeling Coherence Helpers**: `mem_strictHullA_descent_limit`,
   `alphaClosure_eq_of_emb`, and `branch2A_peel_coherent`.
-/

namespace ZFSet

universe u

open Order Ordinal

private lemma le_omega0_mul (α : Ordinal.{u}) : α ≤ Ordinal.omega0 * α := by
  simpa only [one_mul] using mul_le_mul_left Ordinal.one_lt_omega0.le α

theorem lt_of_lt_omega0_mul_of_isMultIndec {α τ : Ordinal.{u}}
    (hM : IsMultIndec α) (h : α < Ordinal.omega0 * τ) : α < τ := by
  by_contra hge
  have h1 : Ordinal.omega0 * τ ≤ Ordinal.omega0 * α :=
    mul_le_mul_right (not_lt.mp hge) Ordinal.omega0
  exact h.not_ge (h1.trans_eq hM.omega0_mul_eq)

private lemma strictHullA_subset_of_isSigma1SubA {ρ : Ordinal.{u}} {A H X : Set ZFSet.{u}}
    (hH : IsSigma1SubA ρ A H) (hXH : X ⊆ H) : StrictHullA ρ A X ⊆ H := by
  rintro y ⟨hyJ, m, φ, xs, hxs, u, huJ, hev⟩
  have hxsH : ∀ i, xs i ∈ H := fun i ↦ hXH (hxs i).1
  let ψ : Delta0A (m + 1) :=
    Delta0A.bdEx (Fin.last m) (Delta0A.bdEx (Fin.last (m + 1))
      (Delta0A.bdEx (Fin.last m).castSucc.castSucc (Delta0A.bdEx (Fin.last (m + 3))
        ((d0AEqPair.mapVars ![(Fin.last m).castSucc.castSucc.castSucc.castSucc,
            (Fin.last (m + 2)).castSucc.castSucc, Fin.last (m + 4)]).and
          ((unifDelta0A.{u} φ).mapVars
            (Fin.snoc (Fin.snoc (fun i : Fin m ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc)
              (Fin.last (m + 2)).castSucc.castSucc) (Fin.last (m + 4))))))))
  have hψ : ∀ w : ZFSet.{u}, ψ.Eval A (Fin.snoc xs w) ↔
      ∃ y' u', w = pair y' u' ∧ (unifDelta0A.{u} φ).Eval A (Fin.snoc (Fin.snoc xs y') u') := by
    intro w
    simp only [ψ, Delta0A.eval_bdEx, Delta0A.eval_and, Delta0A.mapVars_eval]
    constructor
    · rintro ⟨w₁, _, y', _, w₂, _, u', _, hP, hU⟩
      have h1 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs w) w₁) y') w₂) u') ∘
          ![(Fin.last m).castSucc.castSucc.castSucc.castSucc,
            (Fin.last (m + 2)).castSucc.castSucc, Fin.last (m + 4)] = ![w, y', u'] :=
        funext fun i ↦ by match i with | 0 | 1 | 2 => simp
      have h2 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs w) w₁) y') w₂) u') ∘
          Fin.snoc (Fin.snoc (fun i : Fin m ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc)
            (Fin.last (m + 2)).castSucc.castSucc) (Fin.last (m + 4)) =
          Fin.snoc (Fin.snoc xs y') u' := by
        funext i
        cases i using Fin.lastCases with
        | last => simp
        | cast j =>
          cases j using Fin.lastCases with
          | last => simp
          | cast k => simp
      rw [h1, eval_d0A_eq_pair] at hP
      rw [h2] at hU
      exact ⟨y', u', hP, hU⟩
    · rintro ⟨y', u', rfl, hU⟩
      refine ⟨{y'}, by simp [pair], y', by simp, {y', u'}, by simp [pair], u', by simp, ?_, ?_⟩
      · have h1 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs (pair y' u'))
            {y'}) y') {y', u'}) u') ∘
            ![(Fin.last m).castSucc.castSucc.castSucc.castSucc,
              (Fin.last (m + 2)).castSucc.castSucc, Fin.last (m + 4)] =
            ![pair y' u', y', u'] :=
          funext fun i ↦ by match i with | 0 | 1 | 2 => simp
        rw [h1, eval_d0A_eq_pair]
      · have h2 : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs (pair y' u'))
            {y'}) y') {y', u'}) u') ∘
            Fin.snoc (Fin.snoc (fun i : Fin m ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc)
              (Fin.last (m + 2)).castSucc.castSucc) (Fin.last (m + 4)) =
            Fin.snoc (Fin.snoc xs y') u' := by
          funext i
          cases i using Fin.lastCases with
          | last => simp
          | cast j =>
            cases j using Fin.lastCases with
            | last => simp
            | cast k => simp
        rw [h2]; exact hU
  have hρPos : 0 < ρ := by
    by_contra h0
    rw [nonpos_iff_eq_zero.mp (not_lt.mp h0), jensen_zero] at hyJ
    exact notMem_empty _ hyJ
  have hEx : ∃ w ∈ jensen ρ, ψ.Eval A (Fin.snoc xs w) :=
    ⟨pair y u, (isRudClosedSet_jensen_of_pos hρPos).pair_mem hyJ huJ,
      (hψ _).mpr ⟨y, u, rfl, hev⟩⟩
  obtain ⟨w, hwH, hwEv⟩ := hH.2 m ψ xs hxsH hEx
  obtain ⟨y', u', rfl, hU'⟩ := (hψ w).mp hwEv
  have hwJ : pair y' u' ∈ jensen ρ := hH.1 _ hwH
  have hu'J : u' ∈ jensen ρ :=
    (isTransitive_jensen ρ).mem_trans (show u' ∈ ({y', u'} : ZFSet.{u}) by simp)
      ((isTransitive_jensen ρ).mem_trans (show ({y', u'} : ZFSet.{u}) ∈ pair y' u' by simp [pair])
        hwJ)
  have hyEq : y' = y := unifDelta0A_unique φ hu'J huJ hU' hev
  subst hyEq
  have hD0Fst : IsD0 2 (fun zs : Fin 2 → ZFSet.{u} ↦ ∃ c, zs 0 = pair (zs 1) c) :=
    (IsD0.bdEx_eq_pair (n := 2) 0 (IsD0.of_eq 0 3)).congr fun zs ↦
      ⟨fun ⟨c, hEq⟩ ↦ ⟨zs 1, c, hEq, rfl⟩,
        fun ⟨a', c, hEq, ha'⟩ ↦ ⟨c, by change a' = zs 1 at ha'; rw [hEq, ha']⟩⟩
  obtain ⟨φFst, hφFst⟩ := Delta0A.exists_delta0A_of_isD0 hD0Fst
  obtain ⟨z, hzH, hzEv⟩ := hH.2 1 φFst ![pair y' u']
    (fun i ↦ by match i with | 0 => exact hwH)
    ⟨y', hyJ, (hφFst A _).mpr ⟨u', rfl⟩⟩
  obtain ⟨c, hEq⟩ := (hφFst A _).mp hzEv
  rw [(pair_inj.mp hEq).1]
  exact hzH

private lemma jensen_subset_of_ordSeg_subset {ρ α₀ : Ordinal.{u}} {A H : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hM₀ : IsMultIndec α₀) (hα₀le : α₀ ≤ ρ) (hH : IsSigma1SubA ρ A H)
    (hSeg : ∀ o < α₀, o.toZFSet ∈ H) : ∀ x ∈ jensen α₀, x ∈ H := by
  intro x hx
  have h1 := jensen_subset_strictHullA_ords (A := A) hρ hα₀le x hx
  rw [hM₀.omega0_mul_eq] at h1
  refine strictHullA_subset_of_isSigma1SubA hH (fun z hz ↦ ?_) h1
  obtain ⟨o, ho, rfl⟩ := hz
  exact hSeg o ho

theorem image_ordSeg_of_id {α₀ γ : Ordinal.{u}} {π : ZFSet.{u} → ZFSet.{u}}
    (hM₀ : IsMultIndec α₀) (hγle : γ ≤ α₀) (hId : ∀ x ∈ jensen α₀, π x = x) :
    π '' ordSeg γ = ordSeg γ := by
  ext z; simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨ξ, hξγ, rfl⟩, rfl⟩
    exact ⟨ξ, hξγ, hId _ (toZFSet_mem_jensen_iff.mpr
      (hM₀.omega0_mul_eq.symm ▸ (hξγ.trans_le hγle)))⟩
  · rintro ⟨ξ, hξγ, rfl⟩
    exact ⟨ξ.toZFSet, ⟨ξ, hξγ, rfl⟩, hId _ (toZFSet_mem_jensen_iff.mpr
      (hM₀.omega0_mul_eq.symm ▸ (hξγ.trans_le hγle)))⟩

theorem image_ordListSet_of_emb {ρ₀ τ : Ordinal.{u}} {A₀ Aτ : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hπ : IsSigma1EmbA ρ₀ A₀ τ Aτ π) (hρ₀ : 0 < ρ₀)
    {L : List Ordinal.{u}} (hL : ∀ o ∈ L, o < Ordinal.omega0 * ρ₀) :
    π '' ordListSet L = ordListSet (mapOrdList π L) :=
  (hπ.mapOrdList_set hρ₀ hL).symm

theorem max_lt_limit_of_list {α : Ordinal.{u}} (hLim : IsSuccLimit α) :
    ∀ {L : List Ordinal.{u}}, (∀ o ∈ L, o < α) → ∃ μ < α, ∀ o ∈ L, o < μ
  | [], _ => ⟨0, hLim.bot_lt, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | a :: rest, hL => by
    obtain ⟨μ, hμα, hrest⟩ := max_lt_limit_of_list hLim fun o ho ↦ hL o (List.mem_cons_of_mem a ho)
    have ha1 : a + 1 < α :=
      Order.succ_eq_add_one a ▸ hLim.succ_lt (hL a (List.mem_cons_self ..))
    refine ⟨max μ (a + 1), max_lt hμα ha1, fun o ho ↦ ?_⟩
    rcases List.mem_cons.mp ho with rfl | hmem
    · exact (Order.succ_eq_add_one o ▸ Order.lt_succ o).trans_le (le_max_right _ _)
    · exact (hrest o hmem).trans_le (le_max_left _ _)

/-! ### 1. Canonical Branch 2A Parameter `branch2AParam` -/

/-- A strictly decreasing finite list `p` of ordinals `< ω * ρ` generating all of `jensen ρ` over
`ordSeg α` inside `⟨jensen ρ, A⟩`. -/
def IsBranch2AParam (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) (α : Ordinal.{u})
    (p : List Ordinal.{u}) : Prop :=
  p.Pairwise (· > ·) ∧ (∀ o ∈ p, o < Ordinal.omega0 * ρ) ∧
    ∀ y ∈ jensen ρ, y ∈ StrictHullA ρ A (ordSeg α ∪ ordListSet p)

/-- Existence of a Branch 2A generator parameter at `n = singReductOf β α`. -/
theorem exists_isBranch2AParam {α β : Ordinal.{u}} {n : ℕ}
    (hM : IsMultIndec α) (hβ : 0 < β) (hReg : IsRegularInJensen α β)
    (hSing : IsSigma1SingA (reductTower β n).1 (reductTower β n).2 α) :
    ∃ p : List Ordinal.{u}, IsBranch2AParam (reductTower β n).1 (reductTower β n).2 α p := by
  set ρ := (reductTower β n).1
  set A := (reductTower β n).2
  have hρPos : 0 < ρ := reductTower_pos hβ n
  have hpSpec := reductParam_spec (reductTower_hasParam hβ n)
  have hRedLe : Ordinal.omega0 * reductOrd ρ A ≤ α :=
    omega0_mul_reductOrd_le_of_isSigma1SingA hM hβ hReg n hSing
  refine ⟨reductParam ρ A, hpSpec.1, hpSpec.2.1, fun y hy ↦ ?_⟩
  have h1 := hpSpec.2.2 y hy
  have hSub : ({z | z ∈ jensen (reductOrd ρ A)} ∪ ordListSet (reductParam ρ A)) ⊆
      StrictHullA ρ A (ordSeg α ∪ ordListSet (reductParam ρ A)) := by
    rintro z (hzJ | ⟨o, ho, rfl⟩)
    · have hz := jensen_subset_strictHullA_ords (A := A) hρPos (reductOrd_le hρPos) z hzJ
      exact strictHullA_mono
        (Set.Subset.trans (ordSeg_mono hRedLe) Set.subset_union_left) hz
    · exact subset_strictHullA hρPos (Or.inr ⟨o, ho, rfl⟩)
        (toZFSet_mem_jensen_iff.mpr (hpSpec.2.1 o ho))
  exact (strictHullA_idem hρPos).subset (strictHullA_mono hSub h1)

/-- Lexicographically least strictly decreasing parameter list generating `jensen ρ` over
`ordSeg α`. -/
noncomputable def branch2AParam (ρ : Ordinal.{u}) (A : Set ZFSet.{u}) (α : Ordinal.{u}) :
    List Ordinal.{u} := by
  classical
  exact if h : ∃ p, IsBranch2AParam ρ A α p then
    (WellFounded.min wf_lex_pairwise_gt {q | IsBranch2AParam ρ A α q.val}
      (let ⟨p, hp⟩ := h; ⟨⟨p, hp.1⟩, hp⟩)).val
  else []

theorem branch2AParam_spec {ρ α : Ordinal.{u}} {A : Set ZFSet.{u}}
    (h : ∃ p, IsBranch2AParam ρ A α p) :
    IsBranch2AParam ρ A α (branch2AParam ρ A α) := by
  classical
  simp only [branch2AParam, h, ↓reduceDIte]
  exact WellFounded.min_mem wf_lex_pairwise_gt {q | IsBranch2AParam ρ A α q.val}
    (let ⟨p, hp⟩ := h; ⟨⟨p, hp.1⟩, hp⟩)

theorem branch2AParam_min {ρ α : Ordinal.{u}} {A : Set ZFSet.{u}}
    (h : ∃ p, IsBranch2AParam ρ A α p) {p : List Ordinal.{u}} (hp : IsBranch2AParam ρ A α p) :
    ¬ List.Lex (· < ·) p (branch2AParam ρ A α) := by
  classical
  simp only [branch2AParam, h, ↓reduceDIte]
  exact fun hlex ↦ WellFounded.not_lt_min wf_lex_pairwise_gt {q | IsBranch2AParam ρ A α q.val}
    (x := ⟨p, hp.1⟩) hp hlex

/-- **Exact Reflection of `branch2AParam`**: for `π : ⟨jensen ρ₀, A₀⟩ ≺_{Σ₁} ⟨jensen τ, A ∩ J_τ⟩`
(`τ ≤ ρ`) fixing `jensen α₀` pointwise whose range contains `branch2AParam ρ A α` and lies in
`StrictHullA τ (A ∩ J_τ) (ordSeg α₀ ∪ branch2AParam ρ A α)`, `π` maps `branch2AParam ρ₀ A₀ α₀`
onto `branch2AParam ρ A α`. -/
theorem branch2AParam_eq_of_emb {ρ₀ τ ρ α₀ α : Ordinal.{u}} {A₀ Aτ A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}}
    (hρ₀ : 0 < ρ₀) (hτ : 0 < τ) (hτρ : τ ≤ ρ)
    (hAτ : Aτ = A ∩ {z | z ∈ jensen τ})
    (hπ : IsSigma1EmbA ρ₀ A₀ τ Aτ π)
    (hM₀ : IsMultIndec α₀) (hα₀le : α₀ ≤ α) (hα₀lt : α₀ < ρ₀) (hαle : α ≤ Ordinal.omega0 * ρ)
    (hIdα₀ : ∀ x ∈ jensen α₀, π x = x)
    (hEx : ∃ p, IsBranch2AParam ρ A α p)
    (hSubRan : ∀ o ∈ branch2AParam ρ A α, ∃ x ∈ jensen ρ₀, π x = o.toZFSet)
    (hRanSub : ∀ y : ZFSet.{u}, (∃ x ∈ jensen ρ₀, π x = y) →
      y ∈ StrictHullA τ Aτ (ordSeg α₀ ∪ ordListSet (branch2AParam ρ A α))) :
    mapOrdList π (branch2AParam ρ₀ A₀ α₀) = branch2AParam ρ A α := by
  set p := branch2AParam ρ A α
  have hpSpec : IsBranch2AParam ρ A α p := branch2AParam_spec hEx
  have hρPos : 0 < ρ := hτ.trans_le hτρ
  obtain ⟨p₀, hp₀pw, hp₀lt, hp₀map⟩ := hπ.exists_pullback_ordList hρ₀ hpSpec.1 hSubRan
  have hImgSeg : π '' ordSeg α₀ = ordSeg α₀ := image_ordSeg_of_id hM₀ le_rfl hIdα₀
  have hp₀Good : IsBranch2AParam ρ₀ A₀ α₀ p₀ := by
    refine ⟨hp₀pw, hp₀lt, fun x hx ↦ ?_⟩
    refine strictHullA_reflect hπ ?_ hx ?_
    · rintro z (⟨ζ, hζ, rfl⟩ | ⟨o, ho, rfl⟩)
      · exact toZFSet_mem_jensen_iff.mpr ((hζ.trans hα₀lt).trans_le (le_omega0_mul ρ₀))
      · exact toZFSet_mem_jensen_iff.mpr (hp₀lt o ho)
    · rw [Set.image_union, hImgSeg, image_ordListSet_of_emb hπ hρ₀ hp₀lt, hp₀map]
      exact hRanSub (π x) ⟨x, hx, rfl⟩
  have hEx₀ : ∃ q, IsBranch2AParam ρ₀ A₀ α₀ q := ⟨p₀, hp₀Good⟩
  set r₀ := branch2AParam ρ₀ A₀ α₀
  have hr₀Spec : IsBranch2AParam ρ₀ A₀ α₀ r₀ := branch2AParam_spec hEx₀
  rcases list_lex_trichotomy r₀ p₀ with hLex | hEq | hLex'
  · set r := mapOrdList π r₀
    have hrPw : r.Pairwise (· > ·) := hπ.mapOrdList_pairwise hρ₀ hr₀Spec.2.1 hr₀Spec.1
    have hrLt : ∀ o ∈ r, o < Ordinal.omega0 * ρ := fun o ho ↦
      (hπ.mapOrdList_lt hρ₀ hr₀Spec.2.1 o ho).trans_le (mul_le_mul_right hτρ Ordinal.omega0)
    have hrLex : List.Lex (· < ·) r p :=
      hp₀map ▸ hπ.mapOrdList_lex hρ₀ hr₀Spec.2.1 hp₀lt hLex
    have hrGood : IsBranch2AParam ρ A α r := by
      refine ⟨hrPw, hrLt, fun y hy ↦ ?_⟩
      have hSub : (ordSeg α ∪ ordListSet p) ⊆ StrictHullA ρ A (ordSeg α ∪ ordListSet r) := by
        rintro z (⟨ζ, hζα, rfl⟩ | ⟨o, hop, rfl⟩)
        · exact subset_strictHullA hρPos (Or.inl ⟨ζ, hζα, rfl⟩)
            (toZFSet_mem_jensen_iff.mpr (hζα.trans_le hαle))
        · have hmem : o.toZFSet ∈ π '' ordListSet p₀ := by
            rw [image_ordListSet_of_emb hπ hρ₀ hp₀lt, hp₀map]; exact ⟨o, hop, rfl⟩
          obtain ⟨_, ⟨o₀, ho₀, rfl⟩, hoEq⟩ := hmem
          have ho₀H : o₀.toZFSet ∈ StrictHullA ρ₀ A₀ (ordSeg α₀ ∪ ordListSet r₀) :=
            hr₀Spec.2.2 _ (toZFSet_mem_jensen_iff.mpr (hp₀lt o₀ ho₀))
          have hPush := strictHullA_pushforward hπ ⟨o₀.toZFSet, ho₀H, hoEq⟩
          rw [Set.image_union, hImgSeg, image_ordListSet_of_emb hπ hρ₀ hr₀Spec.2.1] at hPush
          have hLift : StrictHullA τ Aτ (ordSeg α₀ ∪ ordListSet r) ⊆
              StrictHullA ρ A (ordSeg α₀ ∪ ordListSet r) :=
            strictHullA_mono_level hτρ (A₁ := Aτ) (A₂ := A) (fun x hx ↦ by
              rw [hAτ]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩)
          exact strictHullA_mono (Set.union_subset_union_left _ (ordSeg_mono hα₀le)) (hLift hPush)
      exact (strictHullA_idem hρPos).subset (strictHullA_mono hSub (hpSpec.2.2 y hy))
    exact False.elim (branch2AParam_min hEx hrGood hrLex)
  · rw [hEq, hp₀map]
  · exact False.elim (branch2AParam_min hEx₀ hp₀Good hLex')

/-! ### 2. Branch 2A Tower Reflection Theorem -/

/-- **Branch 2A Tower Reflection Theorem**: collapsing a cofinal `H ≺_{Σ₁} ⟨jensen τLam, ALam⟩`
(`τLam ≤ (reductTower β n).1`, `ALam = A_n ∩ jensen τLam`) with `α.toZFSet ∈ H`, `H ∩ α = α₀`,
and a singularizing witness inside `H` recovers a collapsed singularizing level `β₀ ≤ β` with
`singLevel α₀ = β₀`, `singReductOf β₀ α₀ = n`, `reductTower β₀ n = (ρ₀, A₀)`, `α₀ < ρ₀`, and
`IsSuccLimit ρ₀`. -/
theorem branch2A_reflection {α β τLam α₀ : Ordinal.{u}} {H : Set ZFSet.{u}}
    (hM : IsMultIndec α) (hβ : 0 < β) (hReg : IsRegularInJensen α β)
    (hτLim : IsSuccLimit τLam)
    (hτLamLe : τLam ≤ (reductTower β (singReductOf β α)).1)
    (hAmLam : IsAmenable τLam
      ((reductTower β (singReductOf β α)).2 ∩ {z | z ∈ jensen τLam}))
    (hH : IsSigma1SubA τLam
      ((reductTower β (singReductOf β α)).2 ∩ {z | z ∈ jensen τLam}) H)
    (hHsup : hullSupOrd H = τLam) (hαH : α.toZFSet ∈ H)
    (hM₀ : IsMultIndec α₀) (hα₀α : α₀ < α)
    (hSegα₀ : ∀ o < α₀, o.toZFSet ∈ H)
    (hHα₀ : ∀ o < α, o.toZFSet ∈ H → o < α₀)
    (hSingInH : ∃ (δ : Ordinal.{u}) (q' : List Ordinal.{u}),
      δ < α₀ ∧ (∀ o ∈ q', o.toZFSet ∈ H) ∧
      ∀ ξ < α₀, ∃ η < α₀, ξ ≤ η ∧
        η.toZFSet ∈ StrictHullA τLam
          ((reductTower β (singReductOf β α)).2 ∩ {z | z ∈ jensen τLam})
          (ordSeg δ ∪ ordListSet q')) :
    ∃ (β₀ ρ₀ : Ordinal.{u}) (A₀ : Set ZFSet.{u}) (π : ZFSet.{u} → ZFSet.{u}),
      0 < ρ₀ ∧ IsSuccLimit ρ₀ ∧ α₀ < ρ₀ ∧ 0 < β₀ ∧ β₀ ≤ β ∧
      IsAmenable ρ₀ A₀ ∧
      IsSigma1EmbA ρ₀ A₀ τLam
        ((reductTower β (singReductOf β α)).2 ∩ {z | z ∈ jensen τLam}) π ∧
      (∀ y : ZFSet.{u}, (∃ x ∈ jensen ρ₀, π x = y) ↔ y ∈ H) ∧
      (∀ x ∈ jensen α₀, x ∈ jensen ρ₀ ∧ π x = x) ∧
      π α₀.toZFSet = α.toZFSet ∧
      (∃ β' : Ordinal.{u}, ¬ IsRegularInJensen α₀ (β' + 1)) ∧
      singLevel α₀ = β₀ ∧
      singReductOf β₀ α₀ = singReductOf β α ∧
      reductTower β₀ (singReductOf β α) = (ρ₀, A₀) := by
  set n := singReductOf β α
  set An := (reductTower β n).2
  set ALam := An ∩ {z | z ∈ jensen τLam}
  have hτPos : 0 < τLam := hτLim.bot_lt
  obtain ⟨ρ₀, A₀, π, hρ₀Pos, hρ₀Le, hA₀Sub, hπ, hRan, hFixTr, hAm₀⟩ :=
    exists_jensen_collapse_of_isSigma1SubA hτPos hH
  have hA₀Am : IsAmenable ρ₀ A₀ := hAm₀ hAmLam
  have hαLtτ : α < τLam :=
    lt_of_lt_omega0_mul_of_isMultIndec hM (toZFSet_mem_jensen_iff.mp (hH.1 _ hαH))
  have hJα₀SubH : ∀ x ∈ jensen α₀, x ∈ H :=
    jensen_subset_of_ordSeg_subset hτPos hM₀ (hα₀α.le.trans hαLtτ.le) hH hSegα₀
  have hFixα₀ : ∀ x ∈ jensen α₀, x ∈ jensen ρ₀ ∧ π x = x :=
    hFixTr (jensen α₀) (isTransitive_jensen α₀) hJα₀SubH
  have hIdα₀ : ∀ x ∈ jensen α₀, π x = x := fun x hx ↦ (hFixα₀ x hx).2
  have hα₀Mem : α₀.toZFSet ∈ jensen ρ₀ ∧ π α₀.toZFSet = α.toZFSet := by
    obtain ⟨x, hxJ, hxEq⟩ := (hRan α.toZFSet).mpr hαH
    have hOrd : x.IsOrdinal := by
      have h1 : d0AIsOrdinal.Eval ALam ![π x] :=
        (eval_d0A_isOrdinal ALam).mpr (hxEq ▸ isOrdinal_toZFSet α)
      have hvec : π ∘ ![x] = ![π x] := funext fun i ↦ by match i with | 0 => rfl
      rw [← hvec] at h1
      exact (eval_d0A_isOrdinal A₀).mp ((hπ.eval_delta0 hρ₀Pos d0AIsOrdinal (xs := ![x])
        (fun i ↦ by match i with | 0 => exact hxJ)).mpr h1)
    set a := x.rank
    have haEq : a.toZFSet = x := hOrd.toZFSet_rank_eq
    rw [← haEq] at hxJ hxEq
    have haEqα₀ : a = α₀ := by
      refine le_antisymm ?_ ?_
      · by_contra hgt
        have hlt : α₀ < a := lt_of_not_ge hgt
        have hα₀J : α₀.toZFSet ∈ jensen ρ₀ :=
          toZFSet_mem_jensen_iff.mpr (hlt.trans (toZFSet_mem_jensen_iff.mp hxJ))
        have hMem : π α₀.toZFSet ∈ π a.toZFSet :=
          (hπ.mem_iff hρ₀Pos hα₀J hxJ).mp (Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
        rw [hxEq] at hMem
        obtain ⟨o, hoα, hoEq⟩ := Ordinal.mem_toZFSet_iff.mp hMem
        have hoH : o.toZFSet ∈ H := (hRan o.toZFSet).mp ⟨α₀.toZFSet, hα₀J, hoEq.symm⟩
        have hoα₀ : o < α₀ := hHα₀ o hoα hoH
        have hoJ : o.toZFSet ∈ jensen α₀ :=
          toZFSet_mem_jensen_iff.mpr (hM₀.omega0_mul_eq.symm ▸ hoα₀)
        have hInj := hπ.inj hρ₀Pos hα₀J (hFixα₀ _ hoJ).1
          (hoEq.symm.trans (hIdα₀ _ hoJ).symm)
        exact hoα₀.ne (Ordinal.toZFSet_injective hInj).symm
      · by_contra hlt
        have haα₀ : a < α₀ := lt_of_not_ge hlt
        have haJ : a.toZFSet ∈ jensen α₀ :=
          toZFSet_mem_jensen_iff.mpr (hM₀.omega0_mul_eq.symm ▸ haα₀)
        have hEq : a.toZFSet = α.toZFSet := (hIdα₀ _ haJ).symm.trans hxEq
        exact (haα₀.trans hα₀α).ne (Ordinal.toZFSet_injective hEq)
    exact haEqα₀ ▸ ⟨hxJ, hxEq⟩
  have hα₀Ltρ₀ : α₀ < ρ₀ :=
    lt_of_lt_omega0_mul_of_isMultIndec hM₀ (toZFSet_mem_jensen_iff.mp hα₀Mem.1)
  have hρ₀Lim : IsSuccLimit ρ₀ := by
    refine isSuccLimit_of_cofinal_emb hρ₀Pos hτLim hπ fun ξ hξ ↦ ?_
    have hξJ : ξ.toZFSet ∈ jensen τLam := toZFSet_mem_jensen_iff.mpr hξ
    rw [jensen_of_isSuccLimit hτLim, mem_iUnion] at hξJ
    obtain ⟨⟨σ, hστ⟩, hξσ⟩ := hξJ
    dsimp only at hξσ
    have hξlt : ξ < Ordinal.omega0 * σ := toZFSet_mem_jensen_iff.mp hξσ
    obtain ⟨o, hσo, _, hoH⟩ := exists_ord_mem_of_lt_hullSupOrd hτPos hH (hHsup.symm ▸ hστ)
    obtain ⟨x, hxJ, hxEq⟩ := (hRan o.toZFSet).mpr hoH
    have hOrd : x.IsOrdinal := by
      have h1 : d0AIsOrdinal.Eval ALam ![π x] :=
        (eval_d0A_isOrdinal ALam).mpr (hxEq ▸ isOrdinal_toZFSet o)
      have hvec : π ∘ ![x] = ![π x] := funext fun i ↦ by match i with | 0 => rfl
      rw [← hvec] at h1
      exact (eval_d0A_isOrdinal A₀).mp ((hπ.eval_delta0 hρ₀Pos d0AIsOrdinal (xs := ![x])
        (fun i ↦ by match i with | 0 => exact hxJ)).mpr h1)
    have hxlt : x.rank < Ordinal.omega0 * ρ₀ :=
      toZFSet_mem_jensen_iff.mp (hOrd.toZFSet_rank_eq.symm ▸ hxJ)
    refine ⟨x.rank, hxlt, ?_⟩
    rw [hOrd.toZFSet_rank_eq, hxEq, Ordinal.rank_toZFSet]
    exact hξlt.le.trans hσo
  have hSing₀ : IsSigma1SingA ρ₀ A₀ α₀ := by
    obtain ⟨δ, q', hδα₀, hq'H, hCof⟩ := hSingInH
    obtain ⟨q'', hq''pw, hq''mem⟩ := exists_strictly_decreasing_list q'
    have hq''Ran : ∀ o ∈ q'', ∃ x ∈ jensen ρ₀, π x = o.toZFSet := fun o ho ↦
      (hRan o.toZFSet).mpr (hq'H o ((hq''mem o).mp ho))
    obtain ⟨q₀', _, hq₀'lt, hq₀'map⟩ := hπ.exists_pullback_ordList hρ₀Pos hq''pw hq''Ran
    refine ⟨δ, q₀', hδα₀, hq₀'lt, fun ξ hξ ↦ ?_⟩
    obtain ⟨η, hηα₀, hξη, hηH⟩ := hCof ξ hξ
    have hηJ : η.toZFSet ∈ jensen α₀ :=
      toZFSet_mem_jensen_iff.mpr (hM₀.omega0_mul_eq.symm ▸ hηα₀)
    have hηH'' : η.toZFSet ∈ StrictHullA τLam ALam (ordSeg δ ∪ ordListSet q'') :=
      strictHullA_mono (Set.union_subset_union_right _
        (ordListSet_subset_of_subset fun o ho ↦ (hq''mem o).mpr ho)) hηH
    refine ⟨η, hηα₀, hξη, strictHullA_reflect hπ ?_ (hFixα₀ _ hηJ).1 ?_⟩
    · rintro z (⟨ζ, hζδ, rfl⟩ | ⟨o, ho, rfl⟩)
      · exact toZFSet_mem_jensen_iff.mpr
          (((hζδ.trans hδα₀).trans hα₀Ltρ₀).trans_le (le_omega0_mul ρ₀))
      · exact toZFSet_mem_jensen_iff.mpr (hq₀'lt o ho)
    · rw [hIdα₀ _ hηJ, Set.image_union]
      change η.toZFSet ∈ StrictHullA τLam ALam (π '' ordSeg δ ∪ π '' ordListSet q₀')
      rw [image_ordSeg_of_id hM₀ hδα₀.le hIdα₀, image_ordListSet_of_emb hπ hρ₀Pos hq₀'lt, hq₀'map]
      exact hηH''
  have hFinish : ∀ (β₀ : Ordinal.{u}), 0 < β₀ → β₀ ≤ β →
      reductTower β₀ n = (ρ₀, A₀) → IsRegularInJensen α₀ β₀ →
      (∃ β' : Ordinal.{u}, ¬ IsRegularInJensen α₀ (β' + 1)) ∧
      singLevel α₀ = β₀ ∧ singReductOf β₀ α₀ = n := by
    intro β₀ hβ₀Pos _ hTow0 hReg₀
    have hSing0' : IsSigma1SingA (reductTower β₀ n).1 (reductTower β₀ n).2 α₀ := by
      rw [hTow0]; exact hSing₀
    have hNotReg₀ : ¬ IsRegularInJensen α₀ (β₀ + 1) :=
      exists_not_isRegularInJensen_succ_of_isSigma1SingA hM₀ hβ₀Pos n hSing0'
    have hExR₀ : ∃ β' : Ordinal.{u}, ¬ IsRegularInJensen α₀ (β' + 1) := ⟨β₀, hNotReg₀⟩
    have hSLSpec := singLevel_spec hM₀ hExR₀
    have hSL0 : singLevel α₀ = β₀ := by
      rcases lt_trichotomy (singLevel α₀) β₀ with hlt | hEq | hgt
      · exact False.elim (hSLSpec.1 (hReg₀.mono
          (Order.succ_eq_add_one (singLevel α₀) ▸ Order.succ_le_of_lt hlt)))
      · exact hEq
      · exact False.elim (hNotReg₀ (hSLSpec.2.1.mono
          (Order.succ_eq_add_one β₀ ▸ Order.succ_le_of_lt hgt)))
    have hExS₀ : ∃ k : ℕ, IsSigma1SingA (reductTower β₀ k).1 (reductTower β₀ k).2 α₀ :=
      ⟨n, hSing0'⟩
    have hNotLt : ∀ j < n, ¬ IsSigma1SingA (reductTower β₀ j).1 (reductTower β₀ j).2 α₀ := by
      intro j hj hSingJ
      have hRedLe := omega0_mul_reductOrd_le_of_isSigma1SingA hM₀ hβ₀Pos hReg₀ j hSingJ
      have hρ₀LeRed : ρ₀ ≤ reductOrd (reductTower β₀ j).1 (reductTower β₀ j).2 := by
        have h1 := reductTower_le hβ₀Pos (Nat.succ_le_of_lt hj)
        rw [hTow0, reductTower_succ] at h1
        exact h1
      exact (hα₀Ltρ₀.trans_le (hρ₀LeRed.trans (le_omega0_mul _))).not_ge hRedLe
    have hSR0 : singReductOf β₀ α₀ = n := by
      rcases lt_trichotomy (singReductOf β₀ α₀) n with hlt | hEq | hgt
      · exact False.elim (hNotLt _ hlt (singReductOf_spec hExS₀).1)
      · exact hEq
      · exact False.elim ((singReductOf_spec hExS₀).2 n hgt hSing0')
    exact ⟨hExR₀, hSL0, hSR0⟩
  have hCasesN : n = 0 ∨ ∃ k, n = k + 1 := by
    cases n with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr ⟨k, rfl⟩
  rcases hCasesN with hn | ⟨k, hn⟩
  · have hρEqβ : (reductTower β n).1 = β := by rw [hn, reductTower_zero]
    have hAnEmpty : An = ∅ := by change (reductTower β n).2 = ∅; rw [hn, reductTower_zero]
    have hALamEmpty : ALam = ∅ := by
      ext z; simp only [ALam, hAnEmpty, Set.empty_inter, Set.mem_empty_iff_false]
    have hA₀Empty : A₀ = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have h1 := (hπ.pred_iff hρ₀Pos (hA₀Sub x hx)).mp hx
      rw [hALamEmpty] at h1; exact h1
    have hτLeβ : τLam ≤ β := hρEqβ ▸ hτLamLe
    have hTow0 : reductTower ρ₀ n = (ρ₀, A₀) := by rw [hn, reductTower_zero, hA₀Empty]
    have hπ1 : IsSigma1EmbA ρ₀ ∅ τLam ALam π := hA₀Empty ▸ hπ
    have hπEmpty : IsSigma1EmbA ρ₀ ∅ τLam ∅ π := hALamEmpty ▸ hπ1
    have hReg₀ : IsRegularInJensen α₀ ρ₀ :=
      isRegularInJensen_reflect_of_lt hρ₀Pos hM₀ hM
        (hα₀Ltρ₀.trans_le (le_omega0_mul ρ₀)) hπEmpty hα₀Mem.2 (hReg.mono hτLeβ)
    obtain ⟨hExR₀, hSL0, hSR0⟩ := hFinish ρ₀ hρ₀Pos (hρ₀Le.trans hτLeβ) hTow0 hReg₀
    exact ⟨ρ₀, ρ₀, A₀, π, hρ₀Pos, hρ₀Lim, hα₀Ltρ₀, hρ₀Pos, hρ₀Le.trans hτLeβ, hA₀Am, hπ, hRan,
      hFixα₀, hα₀Mem.2, hExR₀, hSL0, hSR0, hTow0⟩
  · have hτLamLe' : τLam ≤ (reductTower β (k + 1)).1 := hn ▸ hτLamLe
    have hALamEq' : ALam = (reductTower β (k + 1)).2 ∩ {z | z ∈ jensen τLam} := by
      dsimp only [ALam, An]; rw [hn]
    obtain ⟨β₀, π₀, hβ₀Pos, hβ₀Le, hπ₀, hTow0', hAgree, _, _, _⟩ :=
      exists_iterated_upward_extension_succ_ranges hβ k hτPos hτLamLe' hALamEq'
        hAmLam hρ₀Pos hA₀Sub hπ
    have hTow0 : reductTower β₀ n = (ρ₀, A₀) := hn.symm ▸ hTow0'
    have hρ₀Leβ₀ : ρ₀ ≤ β₀ := by
      have h1 := reductTower_le hβ₀Pos (Nat.zero_le n)
      rw [hTow0, reductTower_zero] at h1; exact h1
    have hπ₀α : π₀ α₀.toZFSet = α.toZFSet := (hAgree α₀.toZFSet hα₀Mem.1).2.trans hα₀Mem.2
    have hReg₀ : IsRegularInJensen α₀ β₀ :=
      isRegularInJensen_reflect_of_lt hβ₀Pos hM₀ hM
        ((hα₀Ltρ₀.trans_le hρ₀Leβ₀).trans_le (le_omega0_mul β₀)) hπ₀ hπ₀α hReg
    obtain ⟨hExR₀, hSL0, hSR0⟩ := hFinish β₀ hβ₀Pos hβ₀Le hTow0 hReg₀
    exact ⟨β₀, ρ₀, A₀, π, hρ₀Pos, hρ₀Lim, hα₀Ltρ₀, hβ₀Pos, hβ₀Le, hA₀Am, hπ, hRan,
      hFixα₀, hα₀Mem.2, hExR₀, hSL0, hSR0, hTow0⟩

/-! ### 3. Limit Descent, `alphaClosure` Agreement, and Peeling Coherence -/

/-- Level-descent helper: at a limit `τLam = ⨆ ξ < lam, τFun ξ` (`IsSuccLimit τLam`) and
`L = ⨆ ξ < lam, f ξ` (`f` monotone on `Iio lam`), any `y ∈ StrictHullA τLam (An ∩ J_{τLam})
(ordSeg L ∪ ordListSet q)` already belongs to
`StrictHullA (τFun ξ) (An ∩ J_{τFun ξ}) (ordSeg (f ξ) ∪ ordListSet q)` for some `ξ < lam`. -/
theorem mem_strictHullA_descent_limit {lam τLam L : Ordinal.{u}}
    {An : Set ZFSet.{u}} {q : List Ordinal.{u}} {τFun f : Ordinal.{u} → Ordinal.{u}}
    (hlamLim : IsSuccLimit lam) (hτLamLim : IsSuccLimit τLam)
    (hτMono : ∀ ξ₁ ξ₂, ξ₁ ≤ ξ₂ → ξ₂ < lam → τFun ξ₁ ≤ τFun ξ₂)
    (hfMono : ∀ ξ₁ ξ₂, ξ₁ ≤ ξ₂ → ξ₂ < lam → f ξ₁ ≤ f ξ₂)
    (hτSup : (⨆ ξ : Set.Iio lam, τFun ξ.val) = τLam)
    (hfSup : (⨆ ξ : Set.Iio lam, f ξ.val) = L)
    {y : ZFSet.{u}}
    (hy : y ∈ StrictHullA τLam (An ∩ {z | z ∈ jensen τLam}) (ordSeg L ∪ ordListSet q)) :
    ∃ ξ < lam, y ∈ StrictHullA (τFun ξ) (An ∩ {z | z ∈ jensen (τFun ξ)})
      (ordSeg (f ξ) ∪ ordListSet q) := by
  obtain ⟨F, hFlt, hyF⟩ := exists_list_strictHullA_ordSeg_union hy
  have hEx1 : ∃ ξ₁ < lam, ∀ ζ ∈ F, ζ < f ξ₁ := by
    clear hyF
    induction F with
    | nil => exact ⟨0, hlamLim.bot_lt, fun _ h ↦ (List.not_mem_nil h).elim⟩
    | cons a rest ih =>
      obtain ⟨ξ₁, hξ₁, hrest⟩ := ih fun ζ hζ ↦ hFlt ζ (List.mem_cons_of_mem a hζ)
      have ha : a < ⨆ ξ : Set.Iio lam, f ξ.val := hfSup.symm ▸ hFlt a (List.mem_cons_self ..)
      have hExA : ∃ ξ₂ < lam, a < f ξ₂ := by
        by_contra hNo; push Not at hNo
        exact ha.not_ge (ciSup_le' fun ξ ↦ hNo ξ.val ξ.property)
      obtain ⟨ξ₂, hξ₂, ha₂⟩ := hExA
      refine ⟨max ξ₁ ξ₂, max_lt hξ₁ hξ₂, fun ζ hζ ↦ ?_⟩
      rcases List.mem_cons.mp hζ with rfl | hmem
      · exact ha₂.trans_le (hfMono ξ₂ _ (le_max_right _ _) (max_lt hξ₁ hξ₂))
      · exact (hrest ζ hmem).trans_le (hfMono ξ₁ _ (le_max_left _ _) (max_lt hξ₁ hξ₂))
  obtain ⟨ξ₁, hξ₁, hFξ₁⟩ := hEx1
  obtain ⟨hyJ, m0, φ, xs, hxs, u, huJ, hev⟩ := hyF
  have hEx2 : ∃ ξ₂ < lam, y ∈ jensen (τFun ξ₂) ∧ u ∈ jensen (τFun ξ₂) ∧
      ∀ i, xs i ∈ jensen (τFun ξ₂) := by
    have hMemEx : ∀ z ∈ jensen τLam, ∃ ξ < lam, z ∈ jensen (τFun ξ) := fun z hz ↦ by
      rw [jensen_of_isSuccLimit hτLamLim, mem_iUnion] at hz
      obtain ⟨⟨σ, hστ⟩, hzσ⟩ := hz
      dsimp only at hzσ
      have hExσ : ∃ ξ < lam, σ ≤ τFun ξ := by
        by_contra hNo; push Not at hNo
        have hστ' : σ < τLam := hστ
        exact hστ'.not_ge (hτSup ▸ ciSup_le' fun ξ : Set.Iio lam ↦ (hNo ξ.val ξ.property).le)
      obtain ⟨ξ, hξ, hle⟩ := hExσ
      exact ⟨ξ, hξ, jensen_subset_of_le hle hzσ⟩
    obtain ⟨ξy, hξy, hyξ⟩ := hMemEx y hyJ
    obtain ⟨ξu, hξu, huξ⟩ := hMemEx u huJ
    have hExI : ∀ i : Fin m0, ∃ ξ < lam, xs i ∈ jensen (τFun ξ) := fun i ↦ hMemEx _ (hxs i).2
    choose ξs hξsLt hξsMem using hExI
    let ξAll := max (max ξy ξu) (Finset.univ.sup ξs)
    have hAllLt : ξAll < lam :=
      max_lt (max_lt hξy hξu) ((Finset.sup_lt_iff hlamLim.bot_lt).mpr fun i _ ↦ hξsLt i)
    refine ⟨ξAll, hAllLt,
      jensen_subset_of_le (hτMono ξy ξAll ((le_max_left _ _).trans (le_max_left _ _)) hAllLt) hyξ,
      jensen_subset_of_le (hτMono ξu ξAll ((le_max_right _ _).trans (le_max_left _ _)) hAllLt) huξ,
      fun i ↦ jensen_subset_of_le
        (hτMono (ξs i) ξAll ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)) hAllLt)
        (hξsMem i)⟩
  obtain ⟨ξ₂, hξ₂, hy₂, hu₂, hxs₂⟩ := hEx2
  set ξ := max ξ₁ ξ₂
  have hξLt : ξ < lam := max_lt hξ₁ hξ₂
  have hτle : τFun ξ₂ ≤ τFun ξ := hτMono ξ₂ ξ (le_max_right _ _) hξLt
  have hfle : f ξ₁ ≤ f ξ := hfMono ξ₁ ξ (le_max_left _ _) hξLt
  have hτξLe : τFun ξ ≤ τLam :=
    hτSup ▸ le_ciSup (f := fun ζ : Set.Iio lam ↦ τFun ζ.val) Ordinal.bddAbove_of_small ⟨ξ, hξLt⟩
  refine ⟨ξ, hξLt, jensen_subset_of_le hτle hy₂, m0, φ, xs, fun i ↦ ⟨?_,
      jensen_subset_of_le hτle (hxs₂ i)⟩, u, jensen_subset_of_le hτle hu₂, ?_⟩
  · rcases (hxs i).1 with ⟨ζ, hζF, hEq⟩ | hQ
    · exact Or.inl ⟨ζ, (hFξ₁ ζ hζF).trans_le hfle, hEq⟩
    · exact Or.inr hQ
  · exact (Delta0A.eval_congr_of_isTransitive (isTransitive_jensen (τFun ξ))
      (A₁ := An ∩ {z | z ∈ jensen (τFun ξ)}) (A₂ := An ∩ {z | z ∈ jensen τLam})
      (fun _ hx ↦ ⟨fun h ↦ ⟨h.1, jensen_subset_of_le hτξLe hx⟩, fun h ↦ ⟨h.1, hx⟩⟩)
      (unifDelta0A.{u} φ) fun idx ↦ by
        cases idx using Fin.lastCases with
        | last => simpa using jensen_subset_of_le hτle hu₂
        | cast j =>
          cases j using Fin.lastCases with
          | last => simpa using jensen_subset_of_le hτle hy₂
          | cast i => simpa using jensen_subset_of_le hτle (hxs₂ i)).mpr hev

/-- Exact agreement of `alphaClosure` under `π : ⟨jensen ρ₀, A₀⟩ ≺_{Σ₁} ⟨jensen τLam, ALam⟩`
at any stage `ξ < lam`. -/
theorem alphaClosure_eq_of_emb {α₀ α τLam τ₀ τξ η₁ : Ordinal.{u}}
    {A₀ ALam An : Set ZFSet.{u}} {q₀ q : List Ordinal.{u}} {π : ZFSet.{u} → ZFSet.{u}}
    (hM₀ : IsMultIndec α₀) (hα₀α : α₀ < α) (hτ₀Pos : 0 < τ₀)
    (hα₀ltτ₀ : α₀ < τ₀) (hτξLe : τξ ≤ τLam)
    (hALamEq : ALam = An ∩ {z | z ∈ jensen τLam})
    (hπξ : IsSigma1EmbA τ₀ (A₀ ∩ {z | z ∈ jensen τ₀}) τξ (ALam ∩ {z | z ∈ jensen τξ}) π)
    (hIdα₀ : ∀ x ∈ jensen α₀, π x = x)
    (hq₀lt : ∀ o ∈ q₀, o < Ordinal.omega0 * τ₀) (hq₀map : mapOrdList π q₀ = q)
    (hClosLt : alphaClosure α τξ An q η₁ < α₀) :
    alphaClosure α₀ τ₀ A₀ q₀ η₁ = alphaClosure α τξ An q η₁ := by
  have hAξEq : ALam ∩ {z | z ∈ jensen τξ} = An ∩ {z | z ∈ jensen τξ} := by
    ext z; simp only [hALamEq, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, jensen_subset_of_le hτξLe h.2⟩, h.2⟩⟩
  have hπξ' : IsSigma1EmbA τ₀ (A₀ ∩ {z | z ∈ jensen τ₀}) τξ (An ∩ {z | z ∈ jensen τξ}) π :=
    hAξEq ▸ hπξ
  have hIterEq : ∀ m : ℕ, alphaIter α₀ τ₀ A₀ q₀ η₁ m = alphaIter α τξ An q η₁ m := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      simp only [alphaIter_succ, ih]
      set δ := alphaIter α τξ An q η₁ m
      have hδLt : δ < α₀ := (le_ciSup Ordinal.bddAbove_of_small m).trans_lt hClosLt
      have hNextLt : alphaStep α τξ An q δ < α₀ :=
        (le_ciSup Ordinal.bddAbove_of_small (m + 1)).trans_lt hClosLt
      have hImg : π '' (ordSeg δ ∪ ordListSet q₀) = ordSeg δ ∪ ordListSet q := by
        rw [Set.image_union, image_ordSeg_of_id hM₀ hδLt.le hIdα₀,
          image_ordListSet_of_emb hπξ' hτ₀Pos hq₀lt, hq₀map]
      have hSetEq : {μ : Ordinal.{u} | ∃ o < α₀, μ = o + 1 ∧
            o.toZFSet ∈ StrictHullA τ₀ (A₀ ∩ {z | z ∈ jensen τ₀}) (ordSeg δ ∪ ordListSet q₀)} =
          {μ : Ordinal.{u} | ∃ o < α, μ = o + 1 ∧
            o.toZFSet ∈ StrictHullA τξ (An ∩ {z | z ∈ jensen τξ}) (ordSeg δ ∪ ordListSet q)} := by
        ext μ; simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨o, hoα₀, rfl, hoH⟩
          have hoJ : o.toZFSet ∈ jensen α₀ :=
            toZFSet_mem_jensen_iff.mpr (hM₀.omega0_mul_eq.symm ▸ hoα₀)
          have hPush := strictHullA_pushforward hπξ' ⟨o.toZFSet, hoH, hIdα₀ _ hoJ⟩
          rw [hImg] at hPush
          exact ⟨o, hoα₀.trans hα₀α, rfl, hPush⟩
        · rintro ⟨o, hoα, rfl, hoH⟩
          have hBdd : BddAbove {μ : Ordinal.{u} | ∃ o' < α, μ = o' + 1 ∧
              o'.toZFSet ∈ StrictHullA τξ (An ∩ {z | z ∈ jensen τξ})
                (ordSeg δ ∪ ordListSet q)} :=
            ⟨α + 1, fun _ ⟨_, ho', hμ, _⟩ ↦ hμ ▸ add_le_add ho'.le le_rfl⟩
          have ho1 : o + 1 ≤ alphaStep α τξ An q δ := le_csSup hBdd ⟨o, hoα, rfl, hoH⟩
          have hoLt1 : o < o + 1 := Order.succ_eq_add_one o ▸ Order.lt_succ o
          have hoα₀ : o < α₀ := lt_trans (lt_of_lt_of_le hoLt1 ho1) hNextLt
          have hoJα₀ : o.toZFSet ∈ jensen α₀ :=
            toZFSet_mem_jensen_iff.mpr (hM₀.omega0_mul_eq.symm ▸ hoα₀)
          have hoJτ₀ : o.toZFSet ∈ jensen τ₀ :=
            toZFSet_mem_jensen_iff.mpr ((hoα₀.trans hα₀ltτ₀).trans_le (le_omega0_mul τ₀))
          refine ⟨o, hoα₀, rfl, strictHullA_reflect hπξ' ?_ hoJτ₀ ?_⟩
          · rintro z (⟨ζ, hζδ, rfl⟩ | ⟨o', ho', rfl⟩)
            · exact toZFSet_mem_jensen_iff.mpr
                (((hζδ.trans hδLt).trans hα₀ltτ₀).trans_le (le_omega0_mul τ₀))
            · exact toZFSet_mem_jensen_iff.mpr (hq₀lt o' ho')
          · rw [hImg, hIdα₀ _ hoJα₀]; exact hoH
      change sSup _ = sSup _; rw [hSetEq]
  exact iSup_congr hIterEq

/-- Peeling-step coherence helper: given `π : ⟨jensen ρ₀, A₀⟩ ≺_{Σ₁} ⟨jensen τLam, ALam⟩`
with cofinal `H_lam ⊆ range π`, `H_lam` cofinal in `τLam`, and `mapOrdList π q₀' = q₀`, every
peeling step `i ≤ k` agrees across `(ρ₀, A₀, q₀')` and `(ρ, An, q₀)`, with `peelOrd ... k = lam`
and `peelStop ... = k`. -/
theorem branch2A_peel_coherent {α₀ ρ₀ τLam ρ lam : Ordinal.{u}}
    {A₀ ALam An H : Set ZFSet.{u}} {q₀' q₀ : List Ordinal.{u}} {π : ZFSet.{u} → ZFSet.{u}}
    (hM₀ : IsMultIndec α₀) (hρ₀Pos : 0 < ρ₀) (hρ₀Lim : IsSuccLimit ρ₀)
    (hτLim : IsSuccLimit τLam) (hτLamLe : τLam ≤ ρ)
    (hALamEq : ALam = An ∩ {z | z ∈ jensen τLam})
    (hπ : IsSigma1EmbA ρ₀ A₀ τLam ALam π)
    (hRan : ∀ y : ZFSet.{u}, (∃ x ∈ jensen ρ₀, π x = y) ↔ y ∈ H)
    (hIdα₀ : ∀ x ∈ jensen α₀, π x = x)
    (h0 : ∃ θ, IsCofinalInLevel ρ An (ordSeg θ ∪ ordListSet q₀))
    (hθ₀Ltα₀ : peelOrd ρ An q₀ 0 < α₀) (hα₀ltρ₀ : α₀ < ρ₀)
    (hq₀'lt : ∀ o ∈ q₀', o < Ordinal.omega0 * ρ₀) (hq₀'map : mapOrdList π q₀' = q₀)
    (hlamLt : lam < peelOrd ρ An q₀ (peelStop ρ An q₀)) (hlamLim : IsSuccLimit lam)
    (hHlamSub : StrictHullA τLam ALam
        (ordSeg lam ∪ ordListSet (peelList ρ An q₀ (peelStop ρ An q₀))) ⊆ H)
    (hHlamSup : hullSupOrd (StrictHullA τLam ALam
        (ordSeg lam ∪ ordListSet (peelList ρ An q₀ (peelStop ρ An q₀)))) = τLam)
    (hStepBnd : ∀ i < peelStop ρ An q₀, ∀ γi : Ordinal.{u}, peelOrd ρ An q₀ i = γi + 1 →
      hullSupOrd (StrictHullA ρ An (ordSeg γi ∪ ordListSet (peelList ρ An q₀ i))) < τLam)
    (hξBnd : ∀ ξ < lam,
      hullSupOrd (StrictHullA ρ An
        (ordSeg ξ ∪ ordListSet (peelList ρ An q₀ (peelStop ρ An q₀)))) < τLam) :
    let k := peelStop ρ An q₀
    (∀ i ≤ k, mapOrdList π (peelList ρ₀ A₀ q₀' i) = peelList ρ An q₀ i ∧
      ∀ j < i, peelOrd ρ₀ A₀ q₀' j = peelOrd ρ An q₀ j) ∧
    peelOrd ρ₀ A₀ q₀' k = lam ∧ peelStop ρ₀ A₀ q₀' = k := by
  set k := peelStop ρ An q₀
  set q := peelList ρ An q₀ k
  have hHlamCof : IsCofinalInLevel τLam ALam (ordSeg lam ∪ ordListSet q) := hHlamSup
  have hCofOfPush : ∀ Y₀ : Set ZFSet.{u}, (∀ x ∈ Y₀, x ∈ jensen ρ₀) →
      ordSeg lam ∪ ordListSet q ⊆ π '' Y₀ → IsCofinalInLevel ρ₀ A₀ Y₀ := by
    intro Y₀ hY₀J hSub
    refine le_antisymm (hullSupOrd_le fun _ hy ↦ hy.1) ?_
    by_contra hlt
    set σ₀ := hullSupOrd (StrictHullA ρ₀ A₀ Y₀)
    have hσ₀Lt : σ₀ < ρ₀ := lt_of_not_ge hlt
    have hωσ₀ : Ordinal.omega0 * σ₀ < Ordinal.omega0 * ρ₀ :=
      mul_lt_mul_of_pos_left hσ₀Lt Ordinal.omega0_pos
    have hMap := hπ.map_rank_toZFSet hρ₀Pos hωσ₀
    obtain ⟨μ, _, hle, hμH⟩ := (isCofinalInLevel_iff_ords hτLim).mp hHlamCof _ hMap.1
    obtain ⟨x, hxJ, hxEq⟩ := (hRan μ.toZFSet).mpr (hHlamSub hμH)
    have hxIn : x ∈ StrictHullA ρ₀ A₀ Y₀ :=
      strictHullA_reflect hπ hY₀J hxJ (hxEq.symm ▸ strictHullA_mono hSub hμH)
    have hxσ₀ : x ∈ jensen σ₀ :=
      subset_jensen_hullSupOrd ⟨ρ₀, fun _ hy ↦ strictHullA_subset_jensen hy⟩ x hxIn
    have hOrd : x.IsOrdinal := by
      have h1 : d0AIsOrdinal.Eval ALam ![π x] :=
        (eval_d0A_isOrdinal ALam).mpr (hxEq ▸ isOrdinal_toZFSet μ)
      have hvec : π ∘ ![x] = ![π x] := funext fun i ↦ by match i with | 0 => rfl
      rw [← hvec] at h1
      exact (eval_d0A_isOrdinal A₀).mp ((hπ.eval_delta0 hρ₀Pos d0AIsOrdinal (xs := ![x])
        (fun i ↦ by match i with | 0 => exact hxJ)).mpr h1)
    have hμ₀lt : x.rank < Ordinal.omega0 * σ₀ :=
      toZFSet_mem_jensen_iff.mp (hOrd.toZFSet_rank_eq.symm ▸ hxσ₀)
    have hRankLt := (hπ.map_rank_lt_iff hρ₀Pos (hμ₀lt.trans hωσ₀) hωσ₀).mpr hμ₀lt
    rw [hOrd.toZFSet_rank_eq, hxEq, Ordinal.rank_toZFSet] at hRankLt
    exact hRankLt.not_ge hle
  have hNotCofOfBnd : ∀ (Y₀ : Set ZFSet.{u}) (σ : Ordinal.{u}), σ < τLam →
      (∀ y ∈ π '' StrictHullA ρ₀ A₀ Y₀, y ∈ jensen σ) → ¬ IsCofinalInLevel ρ₀ A₀ Y₀ := by
    intro Y₀ σ hστ hBnd hCof
    have hωσ : Ordinal.omega0 * σ < Ordinal.omega0 * τLam :=
      mul_lt_mul_of_pos_left hστ Ordinal.omega0_pos
    obtain ⟨μ, _, hle, hμH⟩ := (isCofinalInLevel_iff_ords hτLim).mp hHlamCof _ hωσ
    obtain ⟨x, hxJ, hxEq⟩ := (hRan μ.toZFSet).mpr (hHlamSub hμH)
    have hOrd : x.IsOrdinal := by
      have h1 : d0AIsOrdinal.Eval ALam ![π x] :=
        (eval_d0A_isOrdinal ALam).mpr (hxEq ▸ isOrdinal_toZFSet μ)
      have hvec : π ∘ ![x] = ![π x] := funext fun i ↦ by match i with | 0 => rfl
      rw [← hvec] at h1
      exact (eval_d0A_isOrdinal A₀).mp ((hπ.eval_delta0 hρ₀Pos d0AIsOrdinal (xs := ![x])
        (fun i ↦ by match i with | 0 => exact hxJ)).mpr h1)
    have hxlt : x.rank < Ordinal.omega0 * ρ₀ :=
      toZFSet_mem_jensen_iff.mp (hOrd.toZFSet_rank_eq.symm ▸ hxJ)
    obtain ⟨ν, hνlt, hxleν, hνH⟩ := (isCofinalInLevel_iff_ords hρ₀Lim).mp hCof x.rank hxlt
    have hπνMem : π ν.toZFSet ∈ jensen σ := hBnd _ ⟨ν.toZFSet, hνH, rfl⟩
    have hMapν := hπ.map_rank_toZFSet hρ₀Pos hνlt
    have hRankLt : (π ν.toZFSet).rank < Ordinal.omega0 * σ :=
      toZFSet_mem_jensen_iff.mp (hMapν.2.symm ▸ hπνMem)
    have hLeRank : (π x.rank.toZFSet).rank ≤ (π ν.toZFSet).rank := by
      rcases hxleν.eq_or_lt with hEq | hlt
      · rw [hEq]
      · exact ((hπ.map_rank_lt_iff hρ₀Pos hxlt hνlt).mpr hlt).le
    rw [hOrd.toZFSet_rank_eq, hxEq, Ordinal.rank_toZFSet] at hLeRank
    exact hRankLt.not_ge (hle.trans hLeRank)
  have hSubALam : ∀ X : Set ZFSet.{u}, StrictHullA τLam ALam X ⊆ StrictHullA ρ An X := fun X ↦
    strictHullA_mono_level hτLamLe (A₁ := ALam) (A₂ := An) (fun _ hx ↦ by
      rw [hALamEq]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx⟩⟩)
  have h0' : ∃ θ, IsCofinalInLevel ρ₀ A₀ (ordSeg θ ∪ ordListSet q₀') := by
    refine ⟨peelOrd ρ An q₀ 0, hCofOfPush _ ?_ ?_⟩
    · rintro z (⟨ζ, hζ, rfl⟩ | ⟨o, ho, rfl⟩)
      · exact toZFSet_mem_jensen_iff.mpr
          (((hζ.trans hθ₀Ltα₀).trans hα₀ltρ₀).trans_le (le_omega0_mul ρ₀))
      · exact toZFSet_mem_jensen_iff.mpr (hq₀'lt o ho)
    · rw [Set.image_union, image_ordSeg_of_id hM₀ hθ₀Ltα₀.le hIdα₀,
        image_ordListSet_of_emb hπ hρ₀Pos hq₀'lt, hq₀'map]
      exact (Set.union_subset_union_left _ (ordSeg_mono hlamLt.le)).trans
        (peel_gens_subset_of_le_stop h0 (Nat.zero_le k) le_rfl)
  have hPeelInd : ∀ i ≤ k,
      (∀ o ∈ peelList ρ₀ A₀ q₀' i, o < Ordinal.omega0 * ρ₀) ∧
      mapOrdList π (peelList ρ₀ A₀ q₀' i) = peelList ρ An q₀ i ∧
      ∀ j < i, peelOrd ρ₀ A₀ q₀' j = peelOrd ρ An q₀ j := by
    intro i; induction i with
    | zero => exact fun _ ↦ ⟨hq₀'lt, hq₀'map, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
    | succ i ih =>
      intro hi1
      have hiLt : i < k := Nat.lt_of_succ_le hi1
      obtain ⟨hLiLt, hLiMap, hPrev⟩ := ih hiLt.le
      have hNotDone : ¬ ¬ ∃ δ, peelOrd ρ An q₀ i = δ + 1 := (peelStop_spec h0).2 i hiLt
      push Not at hNotDone
      obtain ⟨γi, hγi⟩ := hNotDone
      have hγi1Ltα₀ : γi + 1 < α₀ :=
        hγi ▸ (peelOrd_antitone_le_stop h0 (Nat.zero_le i) hiLt.le).trans_lt hθ₀Ltα₀
      have hγiLtα₀ : γi < α₀ := (Order.succ_eq_add_one γi ▸ Order.lt_succ γi).trans hγi1Ltα₀
      have hCofUp : IsCofinalInLevel ρ₀ A₀
          (ordSeg (γi + 1) ∪ ordListSet (peelList ρ₀ A₀ q₀' i)) := by
        refine hCofOfPush _ ?_ ?_
        · rintro z (⟨ζ, hζ, rfl⟩ | ⟨o, ho, rfl⟩)
          · exact toZFSet_mem_jensen_iff.mpr
              (((hζ.trans hγi1Ltα₀).trans hα₀ltρ₀).trans_le (le_omega0_mul ρ₀))
          · exact toZFSet_mem_jensen_iff.mpr (hLiLt o ho)
        · rw [Set.image_union, image_ordSeg_of_id hM₀ hγi1Ltα₀.le hIdα₀,
            image_ordListSet_of_emb hπ hρ₀Pos hLiLt, hLiMap, ← hγi]
          exact (Set.union_subset_union_left _ (ordSeg_mono hlamLt.le)).trans
            (peel_gens_subset_of_le_stop h0 hiLt.le le_rfl)
      have hLeUp : peelOrd ρ₀ A₀ q₀' i ≤ γi + 1 := csInf_le' hCofUp
      have hGtLow : γi < peelOrd ρ₀ A₀ q₀' i := by
        by_contra hle
        have hMem : IsCofinalInLevel ρ₀ A₀
            (ordSeg (peelOrd ρ₀ A₀ q₀' i) ∪ ordListSet (peelList ρ₀ A₀ q₀' i)) :=
          csInf_mem (s := {θ | IsCofinalInLevel ρ₀ A₀
            (ordSeg θ ∪ ordListSet (peelList ρ₀ A₀ q₀' i))}) ⟨γi + 1, hCofUp⟩
        have hCofLow : IsCofinalInLevel ρ₀ A₀
            (ordSeg γi ∪ ordListSet (peelList ρ₀ A₀ q₀' i)) :=
          isCofinalInLevel_mono (Set.union_subset_union_left _ (ordSeg_mono (not_lt.mp hle))) hMem
        refine hNotCofOfBnd _ _ (hStepBnd i hiLt γi hγi) (fun y hy ↦ ?_) hCofLow
        have hPush := strictHullA_pushforward hπ hy
        rw [Set.image_union, image_ordSeg_of_id hM₀ hγiLtα₀.le hIdα₀,
          image_ordListSet_of_emb hπ hρ₀Pos hLiLt, hLiMap] at hPush
        exact subset_jensen_hullSupOrd ⟨ρ, fun _ h ↦ strictHullA_subset_jensen h⟩ y
          (hSubALam _ hPush)
      have hOrdEq : peelOrd ρ₀ A₀ q₀' i = γi + 1 :=
        le_antisymm hLeUp (Order.succ_eq_add_one γi ▸ Order.succ_le_of_lt hGtLow)
      have hList0 := (peelOrd_succ_le_pred h0' hOrdEq).1
      have hList1 := (peelOrd_succ_le_pred h0 hγi).1
      have hγiJα₀ : γi.toZFSet ∈ jensen α₀ :=
        toZFSet_mem_jensen_iff.mpr (hM₀.omega0_mul_eq.symm ▸ hγiLtα₀)
      refine ⟨fun o ho ↦ ?_, ?_, fun j hj ↦ ?_⟩
      · rw [hList0] at ho
        rcases List.mem_cons.mp ho with rfl | hmem
        · exact (hγiLtα₀.trans hα₀ltρ₀).trans_le (le_omega0_mul ρ₀)
        · exact hLiLt o hmem
      · rw [hList0, hList1, mapOrdList_cons, hIdα₀ _ hγiJα₀, Ordinal.rank_toZFSet, hLiMap]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · exact hPrev j hlt
        · exact hOrdEq.trans hγi.symm
  obtain ⟨hLkLt, hLkMap, hPrevOrd⟩ := hPeelInd k le_rfl
  have hlamLtα₀ : lam < α₀ :=
    hlamLt.trans ((peelOrd_antitone_le_stop h0 (Nat.zero_le k) le_rfl).trans_lt hθ₀Ltα₀)
  have hPeelOrdK : peelOrd ρ₀ A₀ q₀' k = lam := by
    refine le_antisymm ?_ ?_
    · refine csInf_le' (hCofOfPush _ ?_ ?_)
      · rintro z (⟨ζ, hζ, rfl⟩ | ⟨o, ho, rfl⟩)
        · exact toZFSet_mem_jensen_iff.mpr
            (((hζ.trans hlamLtα₀).trans hα₀ltρ₀).trans_le (le_omega0_mul ρ₀))
        · exact toZFSet_mem_jensen_iff.mpr (hLkLt o ho)
      · rw [Set.image_union, image_ordSeg_of_id hM₀ hlamLtα₀.le hIdα₀,
          image_ordListSet_of_emb hπ hρ₀Pos hLkLt, hLkMap]
    · have hCofLam : IsCofinalInLevel ρ₀ A₀
          (ordSeg lam ∪ ordListSet (peelList ρ₀ A₀ q₀' k)) := by
        refine hCofOfPush _ ?_ ?_
        · rintro z (⟨ζ, hζ, rfl⟩ | ⟨o, ho, rfl⟩)
          · exact toZFSet_mem_jensen_iff.mpr
              (((hζ.trans hlamLtα₀).trans hα₀ltρ₀).trans_le (le_omega0_mul ρ₀))
          · exact toZFSet_mem_jensen_iff.mpr (hLkLt o ho)
        · rw [Set.image_union, image_ordSeg_of_id hM₀ hlamLtα₀.le hIdα₀,
            image_ordListSet_of_emb hπ hρ₀Pos hLkLt, hLkMap]
      refine le_csInf ⟨lam, hCofLam⟩ fun ξ hξCof ↦ ?_
      by_contra hlt
      have hξlam : ξ < lam := lt_of_not_ge hlt
      refine hNotCofOfBnd _ _ (hξBnd ξ hξlam) (fun y hy ↦ ?_) hξCof
      have hPush := strictHullA_pushforward hπ hy
      rw [Set.image_union, image_ordSeg_of_id hM₀ (hξlam.le.trans hlamLtα₀.le) hIdα₀,
        image_ordListSet_of_emb hπ hρ₀Pos hLkLt, hLkMap] at hPush
      exact subset_jensen_hullSupOrd ⟨ρ, fun _ h ↦ strictHullA_subset_jensen h⟩ y (hSubALam _ hPush)
  have hDoneK : IsPeelDone ρ₀ A₀ q₀' k := fun ⟨δ, hδ⟩ ↦ by
    rw [hPeelOrdK, ← Order.succ_eq_add_one] at hδ
    exact (hlamLim.succ_lt (hδ ▸ Order.lt_succ δ)).ne hδ.symm
  have hStopK : peelStop ρ₀ A₀ q₀' = k := by
    refine le_antisymm ?_ ?_
    · by_contra hgt
      exact (peelStop_spec h0').2 k (lt_of_not_ge hgt) hDoneK
    · by_contra hlt
      have hlt' : peelStop ρ₀ A₀ q₀' < k := lt_of_not_ge hlt
      have hDoneS : ¬ ∃ δ, peelOrd ρ₀ A₀ q₀' (peelStop ρ₀ A₀ q₀') = δ + 1 := (peelStop_spec h0').1
      have hNotDoneS := (peelStop_spec h0).2 _ hlt'
      rw [hPrevOrd _ hlt'] at hDoneS
      exact hNotDoneS hDoneS
  exact ⟨fun i hi ↦ let h := hPeelInd i hi; ⟨h.2.1, h.2.2⟩, hPeelOrdK, hStopK⟩

end ZFSet
