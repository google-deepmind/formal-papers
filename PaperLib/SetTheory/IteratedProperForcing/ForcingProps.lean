module

public import PaperLib.SetTheory.IteratedProperForcing.PfaForcingExt
public import PaperLib.SetTheory.IteratedProperForcing.ModelSupercompact

/-!
# Forcing Calculus, Mixing Lemma, Maximal Principle, and Nice Names

Forcing infrastructure (under standard Lean axioms) over any transitive $\mathrm{ZFC}$-model `M`:

1. **Syntactic Forcing Calculus & Check-Name Identities**:
   - `ZFSet.pfa_mem_check_iff`, `ZFSet.checkName_upair`, `ZFSet.checkName_singleton`,
     `ZFSet.checkName_pair`.
   - `ZFClass.ForcesSub.trans`, `ZFClass.ForcesEq.trans`, `ZFClass.ForcesMem.congr_left`,
     `ZFClass.ForcesMem.congr_right`, `ZFClass.PfaForces.congr_eq`,
     `ZFClass.forcesSub_iff_forall_forcesMem`, `ZFClass.forcesSub_checkName_iff`,
     `ZFClass.forcesEq_checkName_iff`, `ZFClass.forcesMem_checkName_iff`,
     `ZFClass.isUpairBForm`, `ZFClass.isPairBForm`, `ZFClass.forces_isPairBForm_checkName`.
2. **Antichains, Mixing Lemma, and Maximal Principle**:
   - `ZFClass.IsModelCompat`, `ZFClass.IsModelAntichain`, `ZFClass.IsModelMaxAntichain`,
     `ZFClass.antichainsM`, `ZFClass.IsZFCModel.exists_maxAntichain_subset`.
   - `ZFClass.IsZFModel.exists_mixing_name` and `ZFClass.IsZFCModel.exists_forces_witness`.
3. **Nice Subset Names & Nice Ordinal Names**:
   - `ZFClass.niceSubName`, `ZFClass.IsZFCModel.exists_niceSubName`.
   - `ZFClass.ordName`, `ZFClass.IsZFCModel.exists_ordName`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open FirstOrder FirstOrder.Language Ordinal

namespace ZFSet

section CheckNameProps

/-- Membership characterization of `ZFSet.checkName one x`. -/
@[simp]
theorem pfa_mem_check_iff {one x z : ZFSet.{u}} :
    z ∈ checkName one x ↔ ∃ y ∈ x, z = pair (checkName one y) one := by
  have hcheck : checkName one x = iUnion fun y : x ↦ {pair (checkName one y.val) one} :=
    WellFounded.fix_eq _ _ x
  rw [hcheck]
  simp only [mem_iUnion, mem_singleton]
  exact ⟨fun ⟨⟨y, hy⟩, hz⟩ ↦ ⟨y, hy, hz⟩, fun ⟨y, hy, hz⟩ ↦ ⟨⟨y, hy⟩, hz⟩⟩

theorem checkName_upair (one a b : ZFSet.{u}) :
    checkName one {a, b} = pfaUpairN one (checkName one a) (checkName one b) := by
  ext z
  change z ∈ checkName one {a, b} ↔
    z ∈ ({pair (checkName one a) one, pair (checkName one b) one} : ZFSet.{u})
  simp only [pfa_mem_check_iff, mem_insert_iff, mem_singleton]
  constructor
  · rintro ⟨y, rfl | rfl, rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨a, .inl rfl, rfl⟩
    · exact ⟨b, .inr rfl, rfl⟩

theorem checkName_singleton (one a : ZFSet.{u}) :
    checkName one {a} = singletonName one (checkName one a) := by
  ext z
  change z ∈ checkName one {a} ↔ z ∈ ({pair (checkName one a) one} : ZFSet.{u})
  simp only [pfa_mem_check_iff, mem_singleton]
  exact ⟨fun ⟨y, hy, hz⟩ ↦ hy ▸ hz, fun hz ↦ ⟨a, rfl, hz⟩⟩

theorem checkName_pair (one a b : ZFSet.{u}) :
    checkName one (pair a b) = pfaPairN one (checkName one a) (checkName one b) := by
  change checkName one {{a}, {a, b}} =
    pfaUpairN one (singletonName one (checkName one a))
      (pfaUpairN one (checkName one a) (checkName one b))
  rw [checkName_upair, checkName_singleton, checkName_upair]

end CheckNameProps

end ZFSet

namespace ZFClass

/-! ### 1. Syntactic Forcing Calculus and Check-Name Identities -/

section SyntacticCalculus

private noncomputable def tripleRank (x : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) : Ordinal.{u} :=
  max (max x.1.rank x.2.1.rank) x.2.2.rank

private theorem wf_tripleRank : WellFounded (InvImage (· < ·) tripleRank.{u}) :=
  InvImage.wf tripleRank wellFounded_lt

private theorem tripleRank_lt {π s σ π' s' τ π'' s'' ρ : ZFSet.{u}}
    (h1 : ZFSet.pair π s ∈ σ) (h2 : ZFSet.pair π' s' ∈ τ) (h3 : ZFSet.pair π'' s'' ∈ ρ) :
    tripleRank (π, π', π'') < tripleRank (σ, τ, ρ) :=
  max_lt_iff.mpr
    ⟨max_lt_iff.mpr
      ⟨(ZFSet.rank_lt_of_pair_mem h1).trans_le ((le_max_left _ _).trans (le_max_left _ _)),
       (ZFSet.rank_lt_of_pair_mem h2).trans_le ((le_max_right _ _).trans (le_max_left _ _))⟩,
     (ZFSet.rank_lt_of_pair_mem h3).trans_le (le_max_right _ _)⟩

private theorem tripleRank_lt_rev {π s σ π' s' τ π'' s'' ρ : ZFSet.{u}}
    (h1 : ZFSet.pair π s ∈ σ) (h2 : ZFSet.pair π' s' ∈ τ) (h3 : ZFSet.pair π'' s'' ∈ ρ) :
    tripleRank (π'', π', π) < tripleRank (σ, τ, ρ) :=
  max_lt_iff.mpr
    ⟨max_lt_iff.mpr
      ⟨(ZFSet.rank_lt_of_pair_mem h3).trans_le (le_max_right _ _),
       (ZFSet.rank_lt_of_pair_mem h2).trans_le ((le_max_right _ _).trans (le_max_left _ _))⟩,
     (ZFSet.rank_lt_of_pair_mem h1).trans_le ((le_max_left _ _).trans (le_max_left _ _))⟩

/-- Syntactic transitivity of atomic weak forcing `ForcesSub`. -/
theorem ForcesSub.trans {pSet leSet one p σ τ ρ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (h1 : ForcesSub pSet leSet p σ τ) (h2 : ForcesSub pSet leSet p τ ρ) :
    ForcesSub pSet leSet p σ ρ := by
  suffices h : ∀ x : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}, ∀ p : ZFSet.{u},
      ForcesSub pSet leSet p x.1 x.2.1 → ForcesSub pSet leSet p x.2.1 x.2.2 →
      ForcesSub pSet leSet p x.1 x.2.2 from h (σ, τ, ρ) p h1 h2
  intro x
  induction x using wf_tripleRank.induction with
  | h x ih =>
    rcases x with ⟨a, b, c⟩
    intro p hab hbc
    obtain ⟨hp, hab'⟩ := forcesSub_iff.mp hab
    obtain ⟨_, hbc'⟩ := forcesSub_iff.mp hbc
    refine forcesSub_iff.mpr ⟨hp, fun π s hπs hs q hq hqp hqs ↦ ?_⟩
    obtain ⟨r₁, hr₁, hr₁q, π', s', hπ's', hs', hr₁s', hππ', hπ'π⟩ :=
      hab' π s hπs hs q hq hqp hqs
    have hr₁p : ZFSet.pair r₁ p ∈ leSet := hP.2.2.2.1 r₁ hr₁ q hq p hp hr₁q hqp
    obtain ⟨r₂, hr₂, hr₂r₁, π'', s'', hπ''s'', hs'', hr₂s'', hπ'π'', hπ''π'⟩ :=
      hbc' π' s' hπ's' hs' r₁ hr₁ hr₁p hr₁s'
    have hππ'2 := ForcesSub.mono hP hr₂ hr₂r₁ hππ'
    have hπ'π2 := ForcesSub.mono hP hr₂ hr₂r₁ hπ'π
    refine ⟨r₂, hr₂, hP.2.2.2.1 r₂ hr₂ r₁ hr₁ q hq hr₂r₁ hr₁q, π'', s'', hπ''s'', hs'', hr₂s'',
      ih (π, π', π'') (tripleRank_lt hπs hπ's' hπ''s'') r₂ hππ'2 hπ'π'',
      ih (π'', π', π) (tripleRank_lt_rev hπs hπ's' hπ''s'') r₂ hπ''π' hπ'π2⟩

/-- Syntactic transitivity of atomic weak forcing `ForcesEq`. -/
theorem ForcesEq.trans {pSet leSet one p σ τ ρ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (h1 : ForcesEq pSet leSet p σ τ) (h2 : ForcesEq pSet leSet p τ ρ) :
    ForcesEq pSet leSet p σ ρ :=
  ⟨ForcesSub.trans hP h1.1 h2.1, ForcesSub.trans hP h2.2 h1.2⟩

/-- Left congruence of `ForcesMem` with respect to `ForcesEq`. -/
theorem ForcesMem.congr_left {pSet leSet one p σ σ' τ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (heq : ForcesEq pSet leSet p σ σ') (hmem : ForcesMem pSet leSet p σ τ) :
    ForcesMem pSet leSet p σ' τ := by
  refine ⟨hmem.1, fun q hq hqp ↦ ?_⟩
  obtain ⟨r, hr, hrq, π', s', hπ's', hs', hrs', hσπ'⟩ := hmem.2 q hq hqp
  have hrp : ZFSet.pair r p ∈ leSet := hP.2.2.2.1 r hr q hq p hmem.1 hrq hqp
  exact ⟨r, hr, hrq, π', s', hπ's', hs', hrs',
    ForcesEq.trans hP (ForcesEq.mono hP hr hrp heq).symm hσπ'⟩

/-- Right monotonicity of `ForcesMem` with respect to `ForcesSub`. -/
theorem ForcesMem.congr_right {pSet leSet one p σ τ τ' : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hsub : ForcesSub pSet leSet p τ τ') (hmem : ForcesMem pSet leSet p σ τ) :
    ForcesMem pSet leSet p σ τ' := by
  obtain ⟨hp, hsub'⟩ := forcesSub_iff.mp hsub
  refine ⟨hp, fun q hq hqp ↦ ?_⟩
  obtain ⟨r₁, hr₁, hr₁q, π', s', hπ's', hs', hr₁s', hσπ'⟩ := hmem.2 q hq hqp
  have hr₁p : ZFSet.pair r₁ p ∈ leSet := hP.2.2.2.1 r₁ hr₁ q hq p hp hr₁q hqp
  obtain ⟨r₂, hr₂, hr₂r₁, π'', s'', hπ''s'', hs'', hr₂s'', h1, h2⟩ :=
    hsub' π' s' hπ's' hs' r₁ hr₁ hr₁p hr₁s'
  exact ⟨r₂, hr₂, hP.2.2.2.1 r₂ hr₂ r₁ hr₁ q hq hr₂r₁ hr₁q, π'', s'', hπ''s'', hs'', hr₂s'',
    ForcesEq.trans hP (ForcesEq.mono hP hr₂ hr₂r₁ hσπ') ⟨h1, h2⟩⟩

/-- Congruence of general weak forcing `PfaForces` under pointwise `ForcesEq` of names. -/
theorem PfaForces.congr_eq {M : ZFClass.{u}} {pSet leSet one p : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) {α : Type*} {n : ℕ}
    {φ : Language.set.BoundedFormula α n} {v v' : α → ZFSet.{u}} {xs xs' : Fin n → ZFSet.{u}}
    (hv : ∀ a, ForcesEq pSet leSet p (v a) (v' a))
    (hxs : ∀ i, ForcesEq pSet leSet p (xs i) (xs' i))
    (h : PfaForces M pSet leSet p φ v xs) :
    PfaForces M pSet leSet p φ v' xs' := by
  have heval : ∀ {m : ℕ} {q : ZFSet.{u}} {w w' : α → ZFSet.{u}} {ys ys' : Fin m → ZFSet.{u}},
      (∀ a, ForcesEq pSet leSet q (w a) (w' a)) →
      (∀ i, ForcesEq pSet leSet q (ys i) (ys' i)) →
      ∀ t : Language.set.Term (α ⊕ Fin m),
        ForcesEq pSet leSet q (evalSetTerm t w ys) (evalSetTerm t w' ys') := by
    intro m q w w' ys ys' hw hys t
    cases t with
    | var x => cases x with
      | inl a => exact hw a
      | inr i => exact hys i
    | func f _ => exact Empty.elim f
  induction φ generalizing p v v' with
  | falsum => exact h.elim
  | equal t₁ t₂ =>
    exact ForcesEq.trans hP (heval hv hxs t₁).symm (ForcesEq.trans hP h (heval hv hxs t₂))
  | rel R ts =>
    cases R
    exact ForcesMem.congr_right hP (heval hv hxs (ts 1)).1
      (ForcesMem.congr_left hP (heval hv hxs (ts 0)) h)
  | imp φ ψ ihφ ihψ =>
    refine ⟨h.1, fun q hq hqp hφ' ↦ ?_⟩
    have hvq : ∀ a, ForcesEq pSet leSet q (v a) (v' a) := fun a ↦ ForcesEq.mono hP hq hqp (hv a)
    have hxsq : ∀ i, ForcesEq pSet leSet q (xs i) (xs' i) := fun i ↦ ForcesEq.mono hP hq hqp (hxs i)
    have hφ := ihφ (fun a ↦ (hvq a).symm) (fun i ↦ (hxsq i).symm) hφ'
    exact ihψ hvq hxsq (h.2 q hq hqp hφ)
  | all φ ih =>
    refine ⟨h.1, fun τ hτ ↦ ih hv (fun i ↦ ?_) (h.2 τ hτ)⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using forcesEq_refl hP h.1
    · simpa using hxs j

/-- If `⟨π, s⟩ ∈ τ` and `p ≤ s`, then `p ⊩* π ∈ τ`. -/
theorem forcesMem_of_pair_mem {pSet leSet one p π s τ : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hp : p ∈ pSet) (hs : s ∈ pSet) (hps : ZFSet.pair p s ∈ leSet) (hmem : ZFSet.pair π s ∈ τ) :
    ForcesMem pSet leSet p π τ :=
  ⟨hp, fun q hq hqp ↦ ⟨q, hq, hP.2.2.1 q hq, π, s, hmem, hs,
    hP.2.2.2.1 q hq p hp s hs hqp hps, forcesEq_refl hP hq⟩⟩

/-- Syntactic extensionality for `ForcesSub` over any transitive class `M`. -/
theorem forcesSub_iff_forall_forcesMem {M : ZFClass.{u}} (htr : M.IsTransitiveClass)
    {pSet leSet one p σ τ : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hσM : σ ∈ M) (hp : p ∈ pSet) :
    ForcesSub pSet leSet p σ τ ↔
      ∀ π ∈ M, ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        ForcesMem pSet leSet q π σ → ForcesMem pSet leSet q π τ := by
  constructor
  · intro hsub π _ q hq hqp hmem
    exact ForcesMem.congr_right hP (ForcesSub.mono hP hq hqp hsub) hmem
  · intro hall
    refine forcesSub_iff.mpr ⟨hp, fun π s hπs hs q hq hqp hqs ↦ ?_⟩
    have hπM : π ∈ M := pfa_pairL_mem htr (htr.mem_of_mem hσM hπs)
    have hmem : ForcesMem pSet leSet q π σ := forcesMem_of_pair_mem hP hq hs hqs hπs
    obtain ⟨r, hr, hrq, π', s', hπ's', hs', hrs', hEq⟩ :=
      (hall π hπM q hq hqp hmem).2 q hq (hP.2.2.1 q hq)
    exact ⟨r, hr, hrq, π', s', hπ's', hs', hrs', hEq.1, hEq.2⟩

/-- Syntactic extensionality for `ForcesEq` over any transitive class `M`. -/
theorem forcesEq_iff_forall_forcesMem {M : ZFClass.{u}} (htr : M.IsTransitiveClass)
    {pSet leSet one p σ τ : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hσM : σ ∈ M) (hτM : τ ∈ M) (hp : p ∈ pSet) :
    ForcesEq pSet leSet p σ τ ↔
      ∀ π ∈ M, ∀ q ∈ pSet, ZFSet.pair q p ∈ leSet →
        (ForcesMem pSet leSet q π σ ↔ ForcesMem pSet leSet q π τ) := by
  rw [forcesEq_iff, forcesSub_iff_forall_forcesMem htr hP hσM hp,
    forcesSub_iff_forall_forcesMem htr hP hτM hp]
  exact ⟨fun ⟨h1, h2⟩ π hπ q hq hqp ↦ ⟨h1 π hπ q hq hqp, h2 π hπ q hq hqp⟩,
    fun h ↦ ⟨fun π hπ q hq hqp ↦ (h π hπ q hq hqp).1, fun π hπ q hq hqp ↦ (h π hπ q hq hqp).2⟩⟩

/-- Density extraction from `q ⊩* τ ∈ ž`. -/
theorem forcesMem_checkName_left {pSet leSet one q τ z : ZFSet.{u}}
    (h : ForcesMem pSet leSet q τ (ZFSet.checkName one z)) :
    ∀ r ∈ pSet, ZFSet.pair r q ∈ leSet →
      ∃ s ∈ pSet, ZFSet.pair s r ∈ leSet ∧
        ∃ y ∈ z, ForcesEq pSet leSet s τ (ZFSet.checkName one y) := by
  intro r hr hrq
  obtain ⟨s, hs, hsr, π', _, hπ'mem, _, _, hEq⟩ := h.2 r hr hrq
  obtain ⟨y, hy, hpair⟩ := ZFSet.pfa_mem_check_iff.mp hπ'mem
  obtain ⟨rfl, _⟩ := ZFSet.pair_injective hpair
  exact ⟨s, hs, hsr, y, hy, hEq⟩

private noncomputable def checkPairRank (x : ZFSet.{u} × ZFSet.{u}) : Ordinal.{u} :=
  max x.1.rank x.2.rank

private theorem wf_checkPairRank : WellFounded (InvImage (· < ·) checkPairRank.{u}) :=
  InvImage.wf checkPairRank wellFounded_lt

/-- Purely syntactic characterization of `p ⊩* ǎ ⊆ b̌`. -/
theorem forcesSub_checkName_iff {pSet leSet one p a b : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet) :
    ForcesSub pSet leSet p (ZFSet.checkName one a) (ZFSet.checkName one b) ↔ a ⊆ b := by
  suffices h : ∀ x : ZFSet.{u} × ZFSet.{u}, ∀ p ∈ pSet,
      ForcesSub pSet leSet p (ZFSet.checkName one x.1) (ZFSet.checkName one x.2) ↔ x.1 ⊆ x.2 from
    h (a, b) p hp
  intro x
  induction x using wf_checkPairRank.induction with
  | h x ih =>
    rcases x with ⟨a, b⟩
    intro p hp
    constructor
    · intro hsub z hza
      obtain ⟨_, hsub'⟩ := forcesSub_iff.mp hsub
      have hmem : ZFSet.pair (ZFSet.checkName one z) one ∈ ZFSet.checkName one a :=
        ZFSet.pfa_mem_check_iff.mpr ⟨z, hza, rfl⟩
      obtain ⟨r, hr, _, π', _, hπ'mem, _, _, h1, h2⟩ :=
        hsub' (ZFSet.checkName one z) one hmem hP.1 p hp (hP.2.2.1 p hp) (hP.2.2.2.2 p hp)
      obtain ⟨y, hyb, hpair⟩ := ZFSet.pfa_mem_check_iff.mp hπ'mem
      obtain ⟨rfl, _⟩ := ZFSet.pair_injective hpair
      have hlt1 : checkPairRank (z, y) < checkPairRank (a, b) :=
        max_lt_iff.mpr
          ⟨(ZFSet.rank_lt_of_mem hza).trans_le (le_max_left _ _),
           (ZFSet.rank_lt_of_mem hyb).trans_le (le_max_right _ _)⟩
      have hlt2 : checkPairRank (y, z) < checkPairRank (a, b) :=
        max_lt_iff.mpr
          ⟨(ZFSet.rank_lt_of_mem hyb).trans_le (le_max_right _ _),
           (ZFSet.rank_lt_of_mem hza).trans_le (le_max_left _ _)⟩
      have hzy : z ⊆ y := (ih (z, y) hlt1 r hr).mp h1
      have hyz : y ⊆ z := (ih (y, z) hlt2 r hr).mp h2
      have hEq : z = y := ZFSet.ext fun w ↦ ⟨fun hw ↦ hzy hw, fun hw ↦ hyz hw⟩
      exact hEq ▸ hyb
    · intro hsub
      refine forcesSub_iff.mpr ⟨hp, fun π s hπs _ q hq _ _ ↦ ?_⟩
      obtain ⟨y, hya, hpair⟩ := ZFSet.pfa_mem_check_iff.mp hπs
      obtain ⟨rfl, _⟩ := ZFSet.pair_injective hpair
      exact ⟨q, hq, hP.2.2.1 q hq, ZFSet.checkName one y, one,
        ZFSet.pfa_mem_check_iff.mpr ⟨y, hsub hya, rfl⟩, hP.1, hP.2.2.2.2 q hq,
        forcesSub_refl hP hq, forcesSub_refl hP hq⟩

/-- Purely syntactic characterization of `p ⊩* ǎ = b̌`. -/
theorem forcesEq_checkName_iff {pSet leSet one p a b : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet) :
    ForcesEq pSet leSet p (ZFSet.checkName one a) (ZFSet.checkName one b) ↔ a = b := by
  rw [forcesEq_iff, forcesSub_checkName_iff hP hp, forcesSub_checkName_iff hP hp]
  exact ⟨fun ⟨h1, h2⟩ ↦ ZFSet.ext fun z ↦ ⟨fun hz ↦ h1 hz, fun hz ↦ h2 hz⟩,
    fun h ↦ h ▸ ⟨fun _ hz ↦ hz, fun _ hz ↦ hz⟩⟩

/-- Purely syntactic characterization of `p ⊩* ǎ ∈ b̌`. -/
theorem forcesMem_checkName_iff {pSet leSet one p a b : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one) (hp : p ∈ pSet) :
    ForcesMem pSet leSet p (ZFSet.checkName one a) (ZFSet.checkName one b) ↔ a ∈ b := by
  constructor
  · intro hmem
    obtain ⟨s, hs, _, y, hyb, hEq⟩ := forcesMem_checkName_left hmem p hp (hP.2.2.1 p hp)
    exact (forcesEq_checkName_iff hP hs).mp hEq ▸ hyb
  · intro hab
    exact forcesMem_of_pair_mem hP hp hP.1 (hP.2.2.2.2 p hp)
      (ZFSet.pfa_mem_check_iff.mpr ⟨a, hab, rfl⟩)

@[simp]
theorem pfa_bdMem {M : ZFClass.{u}} {pSet leSet p : ZFSet.{u}} {α : Type*} {n : ℕ}
    (t₁ t₂ : Language.set.Term (α ⊕ Fin n)) (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) :
    PfaForces M pSet leSet p (t₁.bdMem t₂) v xs ↔
      ForcesMem pSet leSet p (evalSetTerm t₁ v xs) (evalSetTerm t₂ v xs) := Iff.rfl

/-- Bounded formula asserting that `u` is the unordered pair `{x, y}`:
`∀ t, t ∈ u ↔ t = x ∨ t = y`. -/
def isUpairBForm {α : Type*} {n : ℕ} (x y u : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  let lift : Language.set.Term (α ⊕ Fin n) → Language.set.Term (α ⊕ Fin (n + 1)) :=
    Term.relabel (Sum.map id Fin.castSucc)
  let t : Language.set.Term (α ⊕ Fin (n + 1)) := Term.var (Sum.inr (Fin.last n))
  ((t.bdMem (lift u)).iff ((t.bdEqual (lift x)) ⊔ (t.bdEqual (lift y)))).all

private theorem evalSetTerm_lift {α : Type*} {n : ℕ} (t : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u}) (a : ZFSet.{u}) :
    evalSetTerm (t.relabel (Sum.map id Fin.castSucc)) v (Fin.snoc xs a) =
      evalSetTerm t v xs := by
  cases t with
  | var x =>
    cases x with
    | inl b => rfl
    | inr i => simp [evalSetTerm_var_inr]
  | func f _ => exact Empty.elim f

private theorem realize_lift {M : Type*} [Language.set.Structure M] {α : Type*} {n : ℕ}
    (t : Language.set.Term (α ⊕ Fin n)) (v : α → M) (xs : Fin n → M) (a : M) :
    (t.relabel (Sum.map id Fin.castSucc)).realize (Sum.elim v (Fin.snoc xs a)) =
      t.realize (Sum.elim v xs) := by
  cases t with
  | var x =>
    cases x with
    | inl b => rfl
    | inr i => simp
  | func f _ => exact Empty.elim f

/-- `isUpairBForm` realizes `{x, y} = u` in any transitive class `M`. -/
theorem realize_isUpairBForm {M : ZFClass.{u}} (htr : M.IsTransitiveClass)
    {α : Type*} {n : ℕ} (x y u : Language.set.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    (isUpairBForm x y u).Realize v xs ↔
      (u.realize (Sum.elim v xs)).val =
        {(x.realize (Sum.elim v xs)).val, (y.realize (Sum.elim v xs)).val} := by
  simp only [isUpairBForm, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, Term.realize_bdMem,
    realize_lift]
  simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    constructor
    · intro hz
      have := (h ⟨z, htr.mem_of_mem (u.realize (Sum.elim v xs)).property hz⟩).mp hz
      exact this.imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl | rfl)
      · exact (h (x.realize (Sum.elim v xs))).mpr (.inl rfl)
      · exact (h (y.realize (Sum.elim v xs))).mpr (.inr rfl)
  · intro h a
    have hmem : a.val ∈ (u.realize (Sum.elim v xs)).val ↔
        a.val = (x.realize (Sum.elim v xs)).val ∨ a.val = (y.realize (Sum.elim v xs)).val := by
      rw [h, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    exact hmem.trans ⟨fun h' ↦ h'.imp Subtype.ext Subtype.ext,
      fun h' ↦ h'.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩

/-- Syntactic characterization of forcing `isUpairBForm` on check names. -/
theorem forces_isUpairBForm_checkName_iff {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one p a b : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hone : one ∈ M) (haM : a ∈ M) (hbM : b ∈ M) (hp : p ∈ pSet)
    {α : Type*} {n : ℕ} (x y u : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hx : evalSetTerm x v xs = ZFSet.checkName one a)
    (hy : evalSetTerm y v xs = ZFSet.checkName one b)
    (huM : evalSetTerm u v xs ∈ M) :
    PfaForces M pSet leSet p (isUpairBForm x y u) v xs ↔
      ForcesEq pSet leSet p (evalSetTerm u v xs) (ZFSet.checkName one {a, b}) := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  have habM : ZFSet.checkName one {a, b} ∈ M :=
    hM.pfa_check_mem hone (hrud.2.2.1 haM hbM)
  have hmem_ab : ∀ {q : ZFSet.{u}} {τ : ZFSet.{u}}, q ∈ pSet →
      (ForcesMem pSet leSet q τ (ZFSet.checkName one {a, b}) ↔
        PfaForces M pSet leSet q
          (((Term.var (Sum.inr (Fin.last n))).bdEqual (x.relabel (Sum.map id Fin.castSucc))) ⊔
            ((Term.var (Sum.inr (Fin.last n))).bdEqual (y.relabel (Sum.map id Fin.castSucc))))
          v (Fin.snoc xs τ)) := by
    intro q τ hq
    rw [pfa_sup_iff hP]
    simp only [Term.bdEqual, pfa_equal, evalSetTerm_var_inr, Fin.snoc_last, evalSetTerm_lift,
      hx, hy]
    constructor
    · intro hmem
      refine ⟨hq, fun r hr hrq ↦ ?_⟩
      obtain ⟨s, hs, hsr, z, hz, hEq⟩ := forcesMem_checkName_left hmem r hr hrq
      rcases ZFSet.mem_insert_iff.mp hz with rfl | hz'
      · exact ⟨s, hs, hsr, .inl hEq⟩
      · rw [ZFSet.mem_singleton.mp hz'] at hEq
        exact ⟨s, hs, hsr, .inr hEq⟩
    · rintro ⟨_, hd⟩
      refine forcesMem_of_dense hP hq fun r hr hrq ↦ ?_
      obtain ⟨s, hs, hsr, hEq | hEq⟩ := hd r hr hrq
      · exact ⟨s, hs, hsr, ForcesMem.congr_left hP hEq.symm
          ((forcesMem_checkName_iff hP hs).mpr (ZFSet.mem_insert_iff.mpr (.inl rfl)))⟩
      · exact ⟨s, hs, hsr, ForcesMem.congr_left hP hEq.symm
          ((forcesMem_checkName_iff hP hs).mpr
            (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl))))⟩
  rw [forcesEq_iff_forall_forcesMem htr hP huM habM hp]
  simp only [isUpairBForm, pfa_all, BoundedFormula.iff, pfa_inf_iff hP, pfa_imp,
    pfa_bdMem, evalSetTerm_var_inr, Fin.snoc_last, evalSetTerm_lift]
  constructor
  · rintro ⟨_, hall⟩ τ hτ q hq hqp
    obtain ⟨h1, h2⟩ := hall τ hτ
    exact ⟨fun hmem ↦ (hmem_ab hq).mpr (h1.2 q hq hqp hmem),
      fun hmem ↦ h2.2 q hq hqp ((hmem_ab hq).mp hmem)⟩
  · intro hall
    refine ⟨hp, fun τ hτ ↦
      ⟨⟨hp, fun q hq hqp hmem ↦ (hmem_ab hq).mp ((hall τ hτ q hq hqp).mp hmem)⟩,
       ⟨hp, fun q hq hqp hsup ↦ (hall τ hτ q hq hqp).mpr ((hmem_ab hq).mpr hsup)⟩⟩⟩

/-- Bounded formula asserting that `w` is the Kuratowski ordered pair `⟨x, y⟩`:
`∀ u, u ∈ w ↔ isUpair(x, x, u) ∨ isUpair(x, y, u)`. -/
def isPairBForm {α : Type*} {n : ℕ} (x y w : Language.set.Term (α ⊕ Fin n)) :
    Language.set.BoundedFormula α n :=
  let lift : Language.set.Term (α ⊕ Fin n) → Language.set.Term (α ⊕ Fin (n + 1)) :=
    Term.relabel (Sum.map id Fin.castSucc)
  let u : Language.set.Term (α ⊕ Fin (n + 1)) := Term.var (Sum.inr (Fin.last n))
  ((u.bdMem (lift w)).iff
    ((isUpairBForm (lift x) (lift x) u) ⊔ (isUpairBForm (lift x) (lift y) u))).all

/-- `isPairBForm` realizes `w = ZFSet.pair x y` in any transitive `ZF`-model `M`. -/
theorem realize_isPairBForm {M : ZFClass.{u}} (hM : M.IsZFModel)
    {α : Type*} {n : ℕ} (x y w : Language.set.Term (α ⊕ Fin n))
    (v : α → M) (xs : Fin n → M) :
    (isPairBForm x y w).Realize v xs ↔
      (w.realize (Sum.elim v xs)).val =
        ZFSet.pair (x.realize (Sum.elim v xs)).val (y.realize (Sum.elim v xs)).val := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  simp only [isPairBForm, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, Term.realize_bdMem, realize_isUpairBForm htr, realize_lift]
  simp only [Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  set xv := x.realize (Sum.elim v xs)
  set yv := y.realize (Sum.elim v xs)
  set wv := w.realize (Sum.elim v xs)
  have hsing : ({xv.val, xv.val} : ZFSet.{u}) = {xv.val} := by ext z; simp
  constructor
  · intro h
    rw [ZFSet.pair]
    ext z
    rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton, ← hsing]
    constructor
    · intro hz
      exact (h ⟨z, htr.mem_of_mem wv.property hz⟩).mp hz
    · rintro (rfl | rfl)
      · exact (h ⟨{xv.val, xv.val}, hrud.2.2.1 xv.property xv.property⟩).mpr (.inl rfl)
      · exact (h ⟨{xv.val, yv.val}, hrud.2.2.1 xv.property yv.property⟩).mpr (.inr rfl)
  · intro h u
    change u.val ∈ wv.val ↔ _
    rw [h, ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton, hsing]

/-- Syntactic forcing of `isPairBForm` on check names `(ǎ, b̌, (pair a b)̌)`. -/
theorem forces_isPairBForm_checkName {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one p a b : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hone : one ∈ M) (haM : a ∈ M) (hbM : b ∈ M) (hp : p ∈ pSet)
    {α : Type*} {n : ℕ} (x y w : Language.set.Term (α ⊕ Fin n))
    (v : α → ZFSet.{u}) (xs : Fin n → ZFSet.{u})
    (hx : evalSetTerm x v xs = ZFSet.checkName one a)
    (hy : evalSetTerm y v xs = ZFSet.checkName one b)
    (hw : evalSetTerm w v xs = ZFSet.checkName one (ZFSet.pair a b)) :
    PfaForces M pSet leSet p (isPairBForm x y w) v xs := by
  have hsing : ({a, a} : ZFSet.{u}) = {a} := by ext z; simp
  simp only [isPairBForm, pfa_all, BoundedFormula.iff, pfa_inf_iff hP, pfa_imp,
    pfa_bdMem, evalSetTerm_var_inr, Fin.snoc_last, evalSetTerm_lift, hw]
  refine ⟨hp, fun τ hτ ↦ ⟨⟨hp, fun q hq _ hmem ↦ ?_⟩, ⟨hp, fun q hq _ hsup ↦ ?_⟩⟩⟩
  · rw [pfa_sup_iff hP]
    refine ⟨hq, fun r hr hrq ↦ ?_⟩
    obtain ⟨s, hs, hsr, z, hz, hEq⟩ := forcesMem_checkName_left hmem r hr hrq
    rw [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
    rcases hz with rfl | rfl
    · refine ⟨s, hs, hsr, .inl ?_⟩
      rw [forces_isUpairBForm_checkName_iff hM hP hone haM haM hs _ _ _ _ _
        (by rw [evalSetTerm_lift, hx]) (by rw [evalSetTerm_lift, hx]) (by simpa using hτ)]
      simpa [hsing] using hEq
    · refine ⟨s, hs, hsr, .inr ?_⟩
      rw [forces_isUpairBForm_checkName_iff hM hP hone haM hbM hs _ _ _ _ _
        (by rw [evalSetTerm_lift, hx]) (by rw [evalSetTerm_lift, hy]) (by simpa using hτ)]
      simpa using hEq
  · obtain ⟨_, hd⟩ := (pfa_sup_iff hP _ _ _ _).mp hsup
    refine forcesMem_of_dense hP hq fun r hr hrq ↦ ?_
    obtain ⟨s, hs, hsr, h1 | h2⟩ := hd r hr hrq
    · rw [forces_isUpairBForm_checkName_iff hM hP hone haM haM hs _ _ _ _ _
        (by rw [evalSetTerm_lift, hx]) (by rw [evalSetTerm_lift, hx]) (by simpa using hτ)] at h1
      simp only [evalSetTerm_var_inr, Fin.snoc_last, hsing] at h1
      exact ⟨s, hs, hsr, ForcesMem.congr_left hP h1.symm ((forcesMem_checkName_iff hP hs).mpr
        (by rw [ZFSet.pair]; exact ZFSet.mem_insert_iff.mpr (.inl rfl)))⟩
    · rw [forces_isUpairBForm_checkName_iff hM hP hone haM hbM hs _ _ _ _ _
        (by rw [evalSetTerm_lift, hx]) (by rw [evalSetTerm_lift, hy]) (by simpa using hτ)] at h2
      simp only [evalSetTerm_var_inr, Fin.snoc_last] at h2
      exact ⟨s, hs, hsr, ForcesMem.congr_left hP h2.symm ((forcesMem_checkName_iff hP hs).mpr
        (by rw [ZFSet.pair]; exact ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl))))⟩

end SyntacticCalculus

/-! ### 2. Antichains, Mixing Lemma, and Maximal Principle -/

section AntichainsAndMixing

/-- Compatibility of two conditions `p, q` in `(pSet, leSet)`. -/
def IsModelCompat (pSet leSet p q : ZFSet.{u}) : Prop :=
  p ∈ pSet ∧ q ∈ pSet ∧ ∃ r ∈ pSet, ZFSet.pair r p ∈ leSet ∧ ZFSet.pair r q ∈ leSet

@[simp, grind =]
theorem isModelCompat_iff {pSet leSet p q : ZFSet.{u}} :
    IsModelCompat pSet leSet p q ↔
      p ∈ pSet ∧ q ∈ pSet ∧ ∃ r ∈ pSet, ZFSet.pair r p ∈ leSet ∧ ZFSet.pair r q ∈ leSet :=
  Iff.rfl

theorem not_isModelCompat_empty_pSet (leSet p q : ZFSet.{u}) :
    ¬ IsModelCompat ∅ leSet p q := fun h ↦ ZFSet.notMem_empty p h.1

theorem IsModelCompat.symm {pSet leSet p q : ZFSet.{u}}
    (h : IsModelCompat pSet leSet p q) : IsModelCompat pSet leSet q p :=
  let ⟨hp, hq, r, hr, hrp, hrq⟩ := h; ⟨hq, hp, r, hr, hrq, hrp⟩

/-- `A` is an antichain in `(pSet, leSet)`. -/
def IsModelAntichain (pSet leSet A : ZFSet.{u}) : Prop :=
  A ⊆ pSet ∧ ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ IsModelCompat pSet leSet p q

@[simp, grind =]
theorem isModelAntichain_iff {pSet leSet A : ZFSet.{u}} :
    IsModelAntichain pSet leSet A ↔
      A ⊆ pSet ∧ ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ IsModelCompat pSet leSet p q :=
  Iff.rfl

theorem isModelAntichain_empty (pSet leSet : ZFSet.{u}) :
    IsModelAntichain pSet leSet ∅ :=
  ⟨ZFSet.empty_subset _, fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩

/-- `A` is a maximal antichain in `(pSet, leSet)`. -/
def IsModelMaxAntichain (pSet leSet A : ZFSet.{u}) : Prop :=
  IsModelAntichain pSet leSet A ∧ ∀ p ∈ pSet, ∃ a ∈ A, IsModelCompat pSet leSet p a

@[simp, grind =]
theorem isModelMaxAntichain_iff {pSet leSet A : ZFSet.{u}} :
    IsModelMaxAntichain pSet leSet A ↔
      IsModelAntichain pSet leSet A ∧ ∀ p ∈ pSet, ∃ a ∈ A, IsModelCompat pSet leSet p a :=
  Iff.rfl

theorem uDef_isModelCompat :
    UniformDef IsTransitiveClass.{u} 4
      (fun _ xs ↦ IsModelCompat (xs 0).val (xs 1).val (xs 2).val (xs 3).val) :=
  UniformDef.congr (fun _ htr xs ↦ by
    simp only [isModelCompat_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨r, hr, h1, h2⟩ ↦ ⟨⟨r, htr.mem_of_mem (xs 0).property hr⟩, hr, h1, h2⟩,
       fun ⟨r, hr, h1, h2⟩ ↦ ⟨r.val, hr, h1, h2⟩⟩) <|
    (UniformDef.of_mem 2 0).and <| (UniformDef.of_mem 3 0).and <|
      UniformDef.ex <| (UniformDef.of_mem 0 1).and <|
        (uDef_pairMem.relabel ![0, 3, 2]).and (uDef_pairMem.relabel ![0, 4, 2])

theorem uDef_isModelAntichain :
    UniformDef IsTransitiveClass.{u} 3
      (fun _ xs ↦ IsModelAntichain (xs 0).val (xs 1).val (xs 2).val) :=
  UniformDef.congr (fun _ htr xs ↦ by
    simp only [isModelAntichain_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    refine and_congr_right fun _ ↦
      ⟨fun h p q hp hq hne ↦ h p.val hp q.val hq (fun heq ↦ hne (Subtype.ext heq)),
       fun h p hp q hq hne ↦ h ⟨p, htr.mem_of_mem (xs 2).property hp⟩
         ⟨q, htr.mem_of_mem (xs 2).property hq⟩ hp hq (fun heq ↦ hne
             (congrArg Subtype.val heq))⟩) <|
    (uDef_sub.relabel ![2, 0]).and <| UniformDef.all <| UniformDef.all <|
      (UniformDef.of_mem 1 4).imp <| (UniformDef.of_mem 0 4).imp <|
        (UniformDef.of_eq 1 0).not.imp (uDef_isModelCompat.relabel ![2, 3, 1, 0]).not

theorem uDef_isModelMaxAntichain :
    UniformDef IsTransitiveClass.{u} 3
      (fun _ xs ↦ IsModelMaxAntichain (xs 0).val (xs 1).val (xs 2).val) :=
  UniformDef.congr (fun _ htr xs ↦ by
    simp only [isModelMaxAntichain_iff, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    refine and_congr_right fun _ ↦
      ⟨fun h p hp ↦ let ⟨a, ha, hc⟩ := h p.val hp; ⟨⟨a, htr.mem_of_mem (xs 2).property ha⟩, ha, hc⟩,
       fun h p hp ↦
         let ⟨a, ha, hc⟩ := h ⟨p, htr.mem_of_mem (xs 0).property hp⟩ hp
         ⟨a.val, ha, hc⟩⟩) <|
    uDef_isModelAntichain.and <| UniformDef.all <| (UniformDef.of_mem 0 1).imp <|
      UniformDef.ex <| (UniformDef.of_mem 0 4).and (uDef_isModelCompat.relabel ![2, 3, 1, 0])

/-- The set of all `M`-antichains of `(pSet, leSet)` inside `M`. -/
noncomputable def antichainsM (M : ZFClass.{u}) (pSet leSet : ZFSet.{u}) : ZFSet.{u} :=
  (M.powersetM pSet).sep (IsModelAntichain pSet leSet)

@[simp]
theorem mem_antichainsM_iff {M : ZFClass.{u}} {pSet leSet A : ZFSet.{u}} :
    A ∈ antichainsM M pSet leSet ↔ A ∈ M ∧ IsModelAntichain pSet leSet A := by
  rw [antichainsM, ZFSet.mem_sep, mem_powersetM_iff]
  exact ⟨fun ⟨⟨_, hAM⟩, hA⟩ ↦ ⟨hAM, hA⟩, fun ⟨hAM, hA⟩ ↦ ⟨⟨hA.1, hAM⟩, hA⟩⟩

theorem IsZFModel.antichainsM_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet : ZFSet.{u}} (hpSet : pSet ∈ M) (hleSet : leSet ∈ M) :
    antichainsM M pSet leSet ∈ M :=
  (ModelDef.congr (fun xs ↦ by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
    (((uDef_isModelAntichain.toModelDef hM.isTransitiveClass).fix ⟨pSet, hpSet⟩).fix
      ⟨leSet, hleSet⟩)).sep_mem hM.isTransitiveClass hM.satisfiesComprehension
    (hM.powersetM_mem hpSet)

/-- Inside any `M.IsZFCModel`, every subset `S ⊆ pSet` in `M` contains an antichain `A ∈ M`
maximal in `S` (every `s ∈ S` is compatible with some `a ∈ A`). -/
theorem IsZFCModel.exists_maxAntichain_subset {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one S : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M) (hSM : S ∈ M) (hSsub : S ⊆ pSet) :
    ∃ A ∈ M, A ⊆ S ∧ IsModelAntichain pSet leSet A ∧
      ∀ s ∈ S, ∃ a ∈ A, IsModelCompat pSet leSet s a := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass; let hrud := hzf.isRudimentaryClosed
  obtain ⟨μ, hμCard, e, heM, heBij⟩ := hM.pfa_ord_bijection hSM
  let μS := μ.toZFSet
  have hμM : μS ∈ M := hμCard.1
  let E := (μS.prod μS).sep fun w ↦ ∃ α β : ZFSet.{u}, w = ZFSet.pair α β ∧ α ∈ β
  have hEM : E ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨α, β, hw, hαβ⟩ ↦
          ⟨⟨α, pfa_pairL_mem htr (hw ▸ (xs 0).property)⟩, ⟨β, pfa_pairR_mem htr (hw ▸
              (xs 0).property)⟩,
            hw, hαβ⟩,
        fun ⟨α, β, hw, hαβ⟩ ↦ ⟨α.val, β.val, hw, hαβ⟩⟩) <|
      ModelDef.ex (ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and (ModelDef.of_mem 1 0))).sep_mem
      htr hzf.satisfiesComprehension (hrud.prod_mem hμM hμM)
  have hEiff : ∀ α β, ZFSet.pair α β ∈ E ↔ α ∈ μS ∧ β ∈ μS ∧ α ∈ β := fun α β ↦ by
    simp only [E, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    exact ⟨fun ⟨⟨h1, h2⟩, α', β', hEq, hmem⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq; exact ⟨h1, h2, hmem⟩,
      fun ⟨h1, h2, hmem⟩ ↦ ⟨⟨h1, h2⟩, α, β, rfl, hmem⟩⟩
  have hwf : IsModelWellFounded M μS E :=
    isModelWellFounded_of_wellFounded M <|
      Subrelation.wf (r := InvImage (· < ·) (fun x : μS ↦ x.val.rank))
        (fun h ↦ ZFSet.rank_lt_of_mem ((hEiff _ _).mp h).2.2) (InvImage.wf _ wellFounded_lt)
  let oneZ : ZFSet.{u} := {∅}
  have h0M : (∅ : ZFSet.{u}) ∈ M := hrud.1
  have h1M : oneZ ∈ M := hrud.singleton_mem h0M
  have h1ne0 : oneZ ≠ ∅ := fun h ↦ by
    have hmem : (∅ : ZFSet.{u}) ∈ oneZ := ZFSet.mem_singleton.mpr rfl
    exact ZFSet.notMem_empty ∅ (h ▸ hmem)
  let HasConflict : M → M → Prop := fun a h ↦
    ∃ b : M, b.val ∈ a.val ∧ ZFSet.pair b.val oneZ ∈ h.val ∧
      ∃ s t : M, ZFSet.pair a.val s.val ∈ e ∧ ZFSet.pair b.val t.val ∈ e ∧
        IsModelCompat pSet leSet s.val t.val
  have hConf : ModelDef M 2 fun xs ↦ HasConflict (xs 0) (xs 1) :=
    ModelDef.congr (fun xs ↦ by
      simp only [HasConflict, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      ModelDef.ex <| (ModelDef.of_mem 0 1).and <|
        (((((uDef_pairMem.toModelDef htr).relabel ![1, 0, 2]).fix ⟨oneZ, h1M⟩).relabel
          ![0, 2])).and <|
        ModelDef.ex <| ModelDef.ex <|
          (mDef_pairMem_const htr ⟨e, heM⟩ 3 1).and <|
          (mDef_pairMem_const htr ⟨e, heM⟩ 2 0).and <|
          ((((uDef_isModelCompat.toModelDef htr).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩).relabel
            ![1, 0])
  let G : M → M → M → Prop := fun a h y ↦
    (HasConflict a h ∧ y.val = ∅) ∨ (¬ HasConflict a h ∧ y.val = oneZ)
  have hG : ModelDef M 3 fun xs ↦ G (xs 0) (xs 1) (xs 2) :=
    ModelDef.congr (fun xs ↦ by
      simp only [G, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Subtype.ext_iff]) <|
      ((hConf.relabel ![0, 1]).and (ModelDef.of_const_eq 2 ⟨∅, h0M⟩)).or <|
      ((hConf.relabel ![0, 1]).not.and (ModelDef.of_const_eq 2 ⟨oneZ, h1M⟩))
  have htot : ∀ a : M, a.val ∈ μS → ∀ h : M, ZFSet.IsZFPartialFunc h.val →
      ZFSet.pfaDm h.val = ZFSet.predRel μS E a.val → ∃! y : M, G a h y := fun a _ h _ _ ↦ by
    by_cases hc : HasConflict a h
    · refine ⟨⟨∅, h0M⟩, .inl ⟨hc, rfl⟩, fun y hy ↦ Subtype.ext ?_⟩
      rcases hy with ⟨_, hy0⟩ | ⟨hnc, _⟩
      · exact hy0
      · exact (hnc hc).elim
    · refine ⟨⟨oneZ, h1M⟩, .inr ⟨hc, rfl⟩, fun y hy ↦ Subtype.ext ?_⟩
      rcases hy with ⟨hc', _⟩ | ⟨_, hy1⟩
      · exact (hc hc').elim
      · exact hy1
  obtain ⟨F, hFM, hFpf, hFdom, hFrec⟩ := hzf.exists_wfRec hμM hEM hwf hG htot
  let A := S.sep fun s ↦ ∃ a ∈ μS, ZFSet.pair a s ∈ e ∧ ZFSet.pair a oneZ ∈ F
  have hAM : A ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun ⟨a, ha, h1, h2⟩ ↦ ⟨⟨a, htr.mem_of_mem hμM ha⟩, ha, h1, h2⟩,
        fun ⟨a, ha, h1, h2⟩ ↦ ⟨a.val, ha, h1, h2⟩⟩) <|
      ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨μS, hμM⟩).and <|
        (mDef_pairMem_const htr ⟨e, heM⟩ 0 1).and <|
        (((mDef_pairMem_const htr ⟨F, hFM⟩ 1 0).fix ⟨oneZ, h1M⟩).relabel ![0])).sep_mem
      htr hzf.satisfiesComprehension hSM
  have hpred : ∀ a ∈ μS, ∀ b, b ∈ ZFSet.predRel μS E a ↔ b ∈ a := fun a ha b ↦ by
    rw [ZFSet.mem_predRel_iff, hEiff]
    exact ⟨fun ⟨_, _, _, hba⟩ ↦ hba, fun hba ↦ by
      obtain ⟨α, hαμ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      obtain ⟨β, hβα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hba
      have hbμ : β.toZFSet ∈ μS := Ordinal.toZFSet_mem_toZFSet_iff.mpr (hβα.trans hαμ)
      exact ⟨hbμ, hbμ, ha, hba⟩⟩
  refine ⟨A, hAM, ZFSet.sep_subset, ⟨fun s hs ↦ hSsub (ZFSet.sep_subset hs), ?_⟩, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ hne hcomp
    obtain ⟨_, a₁, ha₁, ha₁s₁, ha₁F⟩ := ZFSet.mem_sep.mp hs₁
    obtain ⟨_, a₂, ha₂, ha₂s₂, ha₂F⟩ := ZFSet.mem_sep.mp hs₂
    obtain ⟨α₁, hα₁, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₁
    obtain ⟨α₂, hα₂, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha₂
    have hlt_or : α₁ < α₂ ∨ α₂ < α₁ := by
      rcases lt_trichotomy α₁ α₂ with h | rfl | h
      · exact .inl h
      · exact (hne (heBij.1.2 α₁.toZFSet ha₁ |>.choose_spec.2 s₁ ha₁s₁ |>.trans
          (heBij.1.2 α₁.toZFSet ha₁ |>.choose_spec.2 s₂ ha₂s₂).symm)).elim
      · exact .inr h
    have habsurd : ∀ {α β s t : ZFSet.{u}}, α ∈ μS → β ∈ μS → α ∈ β →
        ZFSet.pair α s ∈ e → ZFSet.pair β t ∈ e →
        ZFSet.pair α oneZ ∈ F → ZFSet.pair β oneZ ∈ F →
        IsModelCompat pSet leSet t s → False := by
      intro α β s t hα hβ hαβ hαs hβt hαF hβF hc
      have hval : ZFSet.zfApp F β = oneZ :=
        hFpf.2 β (ZFSet.zfApp F β) oneZ (ZFSet.pair_zfApp_mem (hFdom.symm ▸ hβ)) hβF
      have hrec := hFrec ⟨β, htr.mem_of_mem hμM hβ⟩ hβ
      rcases hrec with ⟨_, h0⟩ | ⟨hnc, _⟩
      · exact h1ne0 (hval.symm.trans h0)
      · refine hnc ⟨⟨α, htr.mem_of_mem hμM hα⟩, hαβ, ?_,
          ⟨t, htr.mem_of_mem hSM (ZFSet.pair_mem_prod.mp (heBij.1.1 hβt)).2⟩,
          ⟨s, htr.mem_of_mem hSM (ZFSet.pair_mem_prod.mp (heBij.1.1 hαs)).2⟩, hβt, hαs, hc⟩
        exact ZFSet.pair_mem_zfRestrict_iff.mpr ⟨hαF, (hpred β hβ α).mpr hαβ⟩
    rcases hlt_or with h | h
    · exact habsurd ha₁ ha₂ (Ordinal.toZFSet_mem_toZFSet_iff.mpr h) ha₁s₁ ha₂s₂ ha₁F ha₂F
        hcomp.symm
    · exact habsurd ha₂ ha₁ (Ordinal.toZFSet_mem_toZFSet_iff.mpr h) ha₂s₂ ha₁s₁ ha₂F ha₁F hcomp
  · intro s hs
    obtain ⟨a, ha, has⟩ := heBij.2.2 s hs
    have hrec := hFrec ⟨a, htr.mem_of_mem hμM ha⟩ ha
    have hapF : ZFSet.pair a (ZFSet.zfApp F a) ∈ F := ZFSet.pair_zfApp_mem (hFdom.symm ▸ ha)
    rcases hrec with ⟨⟨b, hba, hbF, s', t, has', hbt, hcomp⟩, _⟩ | ⟨_, h1⟩
    · have hsEq : s' = ⟨s, htr.mem_of_mem hSM hs⟩ :=
        Subtype.ext (heBij.1.2 a ha |>.choose_spec.2 s'.val has' |>.trans
          (heBij.1.2 a ha |>.choose_spec.2 s has).symm)
      have hbμ : b.val ∈ μS :=
        (ZFSet.mem_predRel_iff.mp (ZFSet.pair_mem_zfRestrict_iff.mp hbF).2).1
      have htS : t.val ∈ S := (ZFSet.pair_mem_prod.mp (heBij.1.1 hbt)).2
      refine ⟨t.val, ZFSet.mem_sep.mpr ⟨htS, b.val, hbμ, hbt,
        (ZFSet.pair_mem_zfRestrict_iff.mp hbF).1⟩, ?_⟩
      simpa [hsEq] using hcomp
    · have haF : ZFSet.pair a oneZ ∈ F := h1 ▸ hapF
      have hsp : s ∈ pSet := hSsub hs
      exact ⟨s, ZFSet.mem_sep.mpr ⟨hs, a, ha, has, haF⟩,
        ⟨hsp, hsp, s, hsp, hP.2.2.1 s hsp, hP.2.2.1 s hsp⟩⟩

/-- **Mixing Lemma**: for any antichain `A ∈ M` and partial function `f ∈ M` assigning names to
elements of `A`, there exists a mixed name `τ ∈ M` such that every `a ∈ A` forces `τ = f(a)`. -/
theorem IsZFModel.exists_mixing_name {M : ZFClass.{u}} (hM : M.IsZFModel)
    {pSet leSet one A f : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M) (hAM : A ∈ M) (hfM : f ∈ M)
    (hA : IsModelAntichain pSet leSet A) (hf : ZFSet.IsZFPartialFunc f) :
    ∃ τ ∈ M, ∀ a ∈ A, ∀ σ, ZFSet.pair a σ ∈ f → ForcesEq pSet leSet a τ σ := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let U := ZFSet.trcl (ZFSet.sUnion (ZFSet.pfaRn (ZFSet.zfRestrict f A)))
  have hUM : U ∈ M := hM.trcl_mem (hrud.sUnion_mem (hM.zfRan_mem (hM.zfRestrict_mem hfM hAM)))
  let τ := (U.prod pSet).sep fun z ↦
    ∃ π r : ZFSet.{u}, z = ZFSet.pair π r ∧
      ∃ a ∈ A, ∃ σ s : ZFSet.{u}, ZFSet.pair a σ ∈ f ∧ ZFSet.pair π s ∈ σ ∧
        ZFSet.pair r a ∈ leSet ∧ ZFSet.pair r s ∈ leSet
  have hτM : τ ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      constructor
      · rintro ⟨π, r, hz, a, ha, σ, s, haf, hπs, hra, hrs⟩
        have hπM : π ∈ M := pfa_pairL_mem htr (hz ▸ (xs 0).property)
        have hrM : r ∈ M := pfa_pairR_mem htr (hz ▸ (xs 0).property)
        have haM : a ∈ M := htr.mem_of_mem hAM ha
        have hσM : σ ∈ M := pfa_pairR_mem htr (htr.mem_of_mem hfM haf)
        have hsM : s ∈ M := pfa_pairR_mem htr (htr.mem_of_mem hσM hπs)
        exact ⟨⟨π, hπM⟩, ⟨r, hrM⟩, hz, ⟨a, haM⟩, ha, ⟨σ, hσM⟩, ⟨s, hsM⟩, haf, hπs, hra, hrs⟩
      · rintro ⟨π, r, hz, a, ha, σ, s, haf, hπs, hra, hrs⟩
        exact ⟨π.val, r.val, hz, a.val, ha, σ.val, s.val, haf, hπs, hra, hrs⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        ((uDef_isPair.toModelDef htr).relabel ![1, 0, 2]).and <|
        ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨A, hAM⟩).and <|
        ModelDef.ex <| ModelDef.ex <|
          (mDef_pairMem_const htr ⟨f, hfM⟩ 2 1).and <|
          (uDef_pairMem.toModelDef htr |>.relabel ![4, 0, 1]).and <|
          (mDef_pairMem_const htr ⟨leSet, hleSet⟩ 3 2).and <|
          (mDef_pairMem_const htr ⟨leSet, hleSet⟩ 3 0)).sep_mem
      htr hM.satisfiesComprehension (hrud.prod_mem hUM hpSet)
  refine ⟨τ, hτM, fun a ha σ haf ↦ ⟨?_, ?_⟩⟩
  · have hap : a ∈ pSet := hA.1 ha
    refine forcesSub_iff.mpr ⟨hap, fun π r hπr hr q hq hqa hqr ↦ ?_⟩
    obtain ⟨_, π', r', hEq, a', ha', σ', s', ha'f, hπ's', hr'a', hr's'⟩ := ZFSet.mem_sep.mp hπr
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    have hqa' : ZFSet.pair q a' ∈ leSet := hP.2.2.2.1 q hq r hr a' (hA.1 ha') hqr hr'a'
    have haEq : a' = a := by
      by_contra hne
      exact hA.2 a' ha' a ha hne ⟨hA.1 ha', hap, q, hq, hqa', hqa⟩
    have hσEq : σ' = σ := hf.2 a σ' σ (haEq ▸ ha'f) haf
    have hs'p : s' ∈ pSet := (ZFSet.pair_mem_prod.mp (hP.2.1 hr's')).2
    have hqs' : ZFSet.pair q s' ∈ leSet := hP.2.2.2.1 q hq r hr s' hs'p hqr hr's'
    exact ⟨q, hq, hP.2.2.1 q hq, π, s', hσEq ▸ hπ's', hs'p, hqs',
      forcesSub_refl hP hq, forcesSub_refl hP hq⟩
  · have hap : a ∈ pSet := hA.1 ha
    refine forcesSub_iff.mpr ⟨hap, fun π s hπs hs q hq hqa hqs ↦ ?_⟩
    have hπU : π ∈ U := by
      have hσran : σ ∈ ZFSet.pfaRn (ZFSet.zfRestrict f A) :=
        ZFSet.pfa_mem_ran_i.mpr ⟨a, ZFSet.pair_mem_zfRestrict_iff.mpr ⟨haf, ha⟩⟩
      have hpairU : ZFSet.pair π s ∈ ZFSet.sUnion (ZFSet.pfaRn (ZFSet.zfRestrict f A)) :=
        ZFSet.mem_sUnion.mpr ⟨σ, hσran, hπs⟩
      exact pfa_pairL_mem (ZFSet.isTransitive_trcl _) (ZFSet.subset_trcl _ hpairU)
    have hmem : ZFSet.pair π q ∈ τ := ZFSet.mem_sep.mpr
      ⟨ZFSet.pair_mem_prod.mpr ⟨hπU, hq⟩, π, q, rfl, a, ha, σ, s, haf, hπs, hqa, hqs⟩
    exact ⟨q, hq, hP.2.2.1 q hq, π, q, hmem, hq, hP.2.2.1 q hq,
      forcesSub_refl hP hq, forcesSub_refl hP hq⟩

/-- Helper specializing `mDef_forces` to a 2-variable predicate `(q, τ) ↦ q ⊩* φ(v, xs ⌢ τ)`. -/
private theorem mDef_forces_snoc {M : ZFClass.{u}} (hM : M.IsZFModel) {pSet leSet : ZFSet.{u}}
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M) {α : Type*} {n : ℕ}
    (v : α → M) (xs : Fin n → M) (φ : Language.set.BoundedFormula α (n + 1)) :
    ModelDef M 2 fun ys ↦
      PfaForces M pSet leSet (ys 0).val φ (fun a ↦ (v a).val)
        (Fin.snoc (fun i ↦ (xs i).val) (ys 1).val) := by
  obtain ⟨ψ, hψ⟩ := mDef_forces hM hpSet hleSet v φ
  let g : M ⊕ Fin (n + 2) → M ⊕ Fin 2 :=
    Sum.elim Sum.inl (Fin.cases (Sum.inr 0)
      (Fin.lastCases (Sum.inr 1) (fun j : Fin n ↦ Sum.inl (xs j))))
  refine ⟨ψ.relabel g, fun ys ↦ ?_⟩
  rw [Formula.realize_relabel]
  let args : Fin (n + 2) → M := Fin.cases (ys 0) (Fin.snoc xs (ys 1))
  have hargs : Sum.elim id ys ∘ g = Sum.elim id args := by
    funext t
    rcases t with m | k
    · rfl
    · refine Fin.cases rfl (fun i ↦ ?_) k
      simp only [Function.comp_apply, Sum.elim_inr, g, args, Fin.cases_succ]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  rw [hargs, ← hψ args]
  refine iff_of_eq (congrArg (PfaForces M pSet leSet (ys 0).val φ (fun a ↦ (v a).val)) ?_)
  funext i
  simp only [args, Fin.cases_succ]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- **Maximal Principle**: inside any `M.IsZFCModel`, if `p ⊩* ∃ x, φ(v, xs, x)`, then there
exists a witness name `τ ∈ M` such that `p ⊩* φ(v, xs, τ)`. -/
theorem IsZFCModel.exists_forces_witness {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one p : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M)
    {α : Type*} {n : ℕ} {φ : Language.set.BoundedFormula α (n + 1)}
    {v : α → M} {xs : Fin n → M}
    (hfor : PfaForces M pSet leSet p φ.ex (fun a ↦ (v a).val) (fun i ↦ (xs i).val)) :
    ∃ τ ∈ M, PfaForces M pSet leSet p φ (fun a ↦ (v a).val)
      (Fin.snoc (fun i ↦ (xs i).val) τ) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hp : p ∈ pSet := hfor.mem_pSet
  have hpM : p ∈ M := htr.mem_of_mem hpSet hp
  have hFdef := mDef_forces_snoc hzf hpSet hleSet v xs φ
  let D := pSet.sep fun q ↦ ZFSet.pair q p ∈ leSet ∧
    ∃ τ ∈ M, PfaForces M pSet leSet q φ (fun a ↦ (v a).val) (Fin.snoc (fun i ↦ (xs i).val) τ)
  have hDM : D ∈ M :=
    (ModelDef.congr (fun ys ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact and_congr_right fun _ ↦
        ⟨fun ⟨τ, hτ, hf⟩ ↦ ⟨⟨τ, hτ⟩, hf⟩, fun ⟨τ, hf⟩ ↦ ⟨τ.val, τ.property, hf⟩⟩) <|
      ((mDef_pairMem_const htr ⟨leSet, hleSet⟩ 1 0).fix ⟨p, hpM⟩).and <|
        ModelDef.ex (hFdef.relabel ![1, 0])).sep_mem htr hzf.satisfiesComprehension hpSet
  obtain ⟨A, hAM, hAD, hAanti, hAmax⟩ :=
    hM.exists_maxAntichain_subset hP hpSet hleSet hDM ZFSet.sep_subset
  let HasW : M → M → Prop := fun a y ↦
    y.val.IsOrdinal ∧ ∃ V τ : M, V.val = rankSlice M y.val.rank ∧ τ.val ∈ V.val ∧
      PfaForces M pSet leSet a.val φ (fun b ↦ (v b).val) (Fin.snoc (fun i ↦ (xs i).val) τ.val)
  have hHasW : ModelDef M 2 fun ys ↦ HasW (ys 0) (ys 1) :=
    ModelDef.congr (fun ys ↦ by
      simp only [HasW, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      exact ⟨fun ⟨hOrd, V, τ, hV, hτV, hf⟩ ↦ ⟨V, τ, ⟨hOrd, hV⟩, hτV, hf⟩,
        fun ⟨V, τ, ⟨hOrd, hV⟩, hτV, hf⟩ ↦ ⟨hOrd, V, τ, hV, hτV, hf⟩⟩) <|
      ModelDef.ex <| ModelDef.ex <|
        ((uDef_isRankSlice.toModelDef hzf).relabel ![3, 1]).and <|
        (ModelDef.of_mem 0 1).and (hFdef.relabel ![2, 0])
  let Rmin : M → M → Prop := fun a y ↦
    (HasW a y ∧ ∀ γ : M, γ.val ∈ y.val → ¬ HasW a γ)
  have hRmin : ModelDef M 2 fun ys ↦ Rmin (ys 0) (ys 1) :=
    ModelDef.congr (fun ys ↦ by
      simp only [Rmin, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      hHasW.and (ModelDef.all ((ModelDef.of_mem 0 2).imp (hHasW.relabel ![1, 0]).not))
  have htot : ∀ a : M, a.val ∈ A → ∃! y : M, Rmin a y := fun a haA ↦ by
    obtain ⟨_, _, τ₀, hτ₀M, hτ₀for⟩ := ZFSet.mem_sep.mp (hAD haA)
    let S : Set Ordinal.{u} := {o | ∃ ho : o.toZFSet ∈ M, HasW a ⟨o.toZFSet, ho⟩}
    have hSne : S.Nonempty := by
      let o := τ₀.rank + 1
      have hoM : o.toZFSet ∈ M := hzf.succ_ord_mem (hzf.pfa_rank_mem hτ₀M)
      refine ⟨o, hoM, ZFSet.isOrdinal_toZFSet o, ⟨rankSlice M o, hzf.pfa_rSlice_mem hoM⟩,
        ⟨τ₀, hτ₀M⟩, by rw [Ordinal.rank_toZFSet], mem_rankSlice_iff.mpr
          ⟨ZFSet.mem_vonNeumann.mpr (Order.lt_succ _), hτ₀M⟩, hτ₀for⟩
    obtain ⟨ho₀, hHas0⟩ := csInf_mem hSne
    refine ⟨⟨(sInf S).toZFSet, ho₀⟩, ⟨hHas0, fun γ hγ hγHas ↦ ?_⟩, fun y hy ↦ ?_⟩
    · obtain ⟨o, ho, hγEq⟩ := Ordinal.mem_toZFSet_iff.mp hγ
      have hoS : o ∈ S := ⟨hγEq ▸ γ.property, by convert hγHas using 1; exact Subtype.ext hγEq⟩
      exact not_le_of_gt ho (csInf_le (OrderBot.bddBelow S) hoS)
    · have hyOrd : y.val.IsOrdinal := hy.1.1
      have hyEq : y.val.rank.toZFSet = y.val := hyOrd.toZFSet_rank_eq
      have hyS : y.val.rank ∈ S :=
          ⟨hyEq.symm ▸ y.property, by convert hy.1 using 1; exact Subtype.ext hyEq⟩
      have hle : sInf S ≤ y.val.rank := csInf_le (OrderBot.bddBelow S) hyS
      have hge : y.val.rank ≤ sInf S := by
        by_contra! hlt
        exact hy.2 ⟨(sInf S).toZFSet, ho₀⟩
          (hyEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) hHas0
      exact Subtype.ext (by rw [← hyEq, le_antisymm hge hle])
  obtain ⟨Y, hYM, hYiff⟩ := hRmin.replacement hzf.satisfiesReplacement hAM htot
  let β := Y.rank
  have hβM : β.toZFSet ∈ M := hzf.pfa_rank_mem hYM
  let W := rankSlice M β
  have hWM : W ∈ M := hzf.pfa_rSlice_mem hβM
  have htotChoice : ∀ a ∈ A, ∃ τ ∈ W,
      PfaForces M pSet leSet a φ (fun b ↦ (v b).val) (Fin.snoc (fun i ↦ (xs i).val) τ) :=
          fun a haA ↦ by
    obtain ⟨y, hyR, _⟩ := htot ⟨a, htr.mem_of_mem hAM haA⟩ haA
    have hyY : y.val ∈ Y := (hYiff y.val).mpr ⟨y.property, ⟨a, htr.mem_of_mem hAM haA⟩, haA, hyR⟩
    obtain ⟨_, V, τ, hV, hτV, hτfor⟩ := hyR.1
    refine ⟨τ.val, mem_rankSlice_iff.mpr ⟨ZFSet.mem_vonNeumann.mpr ?_, τ.property⟩, hτfor⟩
    have hτlt : τ.val.rank < y.val.rank :=
      ZFSet.mem_vonNeumann.mp (mem_rankSlice_iff.mp (hV ▸ hτV)).1
    exact hτlt.trans (ZFSet.rank_lt_of_mem hyY)
  obtain ⟨f, hfM, hfFunc, hfSpec⟩ := hM.pfa_exists_choice hAM hWM hFdef htotChoice
  obtain ⟨τ, hτM, hτMix⟩ :=
    hzf.exists_mixing_name hP hpSet hleSet hAM hfM hAanti hfFunc.isZFPartialFunc
  refine ⟨τ, hτM, forces_of_dense hP hp fun q hq hqp ↦ ?_⟩
  obtain ⟨_, hdEx⟩ := (pfa_ex_iff _ _ _).mp hfor
  obtain ⟨r₁, hr₁, hr₁q, σ, hσM, hσfor⟩ := hdEx q hq hqp
  have hr₁D : r₁ ∈ D := ZFSet.mem_sep.mpr
    ⟨hr₁, hP.2.2.2.1 r₁ hr₁ q hq p hp hr₁q hqp, σ, hσM, hσfor⟩
  obtain ⟨a, haA, _, _, r₂, hr₂, hr₂r₁, hr₂a⟩ := hAmax r₁ hr₁D
  obtain ⟨fa, hafa, _⟩ := hfFunc.2 a haA
  have hfor_fa : PfaForces M pSet leSet r₂ φ (fun b ↦ (v b).val) (Fin.snoc (fun i ↦
      (xs i).val) fa) :=
    PfaForces.mono hP hr₂ hr₂a (hfSpec a haA fa hafa)
  have hEq : ForcesEq pSet leSet r₂ fa τ :=
    (ForcesEq.mono hP hr₂ hr₂a (hτMix a haA fa hafa)).symm
  refine ⟨r₂, hr₂, hP.2.2.2.1 r₂ hr₂ r₁ hr₁ q hq hr₂r₁ hr₁q,
    PfaForces.congr_eq hP (fun _ ↦ forcesEq_refl hP hr₂) (fun i ↦ ?_) hfor_fa⟩
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa using hEq
  · simpa using forcesEq_refl hP hr₂

end AntichainsAndMixing

/-! ### 3. Nice Subset Names and Nice Ordinal Names -/

section NiceNames

/-- Canonical nice subset name `σ_F = {⟨x̌, p⟩ | x ∈ X, p ∈ F(x)}` determined by a function
`F : X → antichainsM M pSet leSet`. -/
noncomputable def niceSubName (one X pSet F : ZFSet.{u}) : ZFSet.{u} :=
  ((ZFSet.iUnion fun x : X ↦ {ZFSet.checkName one x.val}).prod pSet).sep fun z ↦
    ∃ x ∈ X, ∃ p ∈ pSet, z = ZFSet.pair (ZFSet.checkName one x) p ∧
      ∃ A, ZFSet.pair x A ∈ F ∧ p ∈ A

@[simp]
theorem mem_niceSubName_iff {one X pSet F z : ZFSet.{u}} :
    z ∈ niceSubName one X pSet F ↔
      ∃ x ∈ X, ∃ p ∈ pSet, z = ZFSet.pair (ZFSet.checkName one x) p ∧
        ∃ A, ZFSet.pair x A ∈ F ∧ p ∈ A := by
  rw [niceSubName, ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, fun ⟨x, hx, p, hp, hz, A, hxA, hpA⟩ ↦
    ⟨hz ▸ ZFSet.pair_mem_prod.mpr
      ⟨ZFSet.mem_iUnion.mpr ⟨⟨x, hx⟩, ZFSet.mem_singleton.mpr rfl⟩, hp⟩,
      x, hx, p, hp, hz, A, hxA, hpA⟩⟩

theorem IsZFModel.niceSubName_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {one X pSet F : ZFSet.{u}} (hone : one ∈ M) (hXM : X ∈ M) (hpSet : pSet ∈ M) (hFM : F ∈ M) :
    niceSubName one X pSet F ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  obtain ⟨cf, hcfM, hcfpf, hcfdom, hcfval⟩ := hM.exists_checkName_func hone hXM
  have himgEq : (ZFSet.iUnion fun x : X ↦ {ZFSet.checkName one x.val}) = ZFSet.pfaRn cf := by
    ext c
    simp only [ZFSet.mem_iUnion, ZFSet.mem_singleton, Subtype.exists, ZFSet.pfa_mem_ran_i]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hcfval x hx⟩
    · rintro ⟨x, hxc⟩
      have hxX : x ∈ X := hcfdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨c, hxc⟩
      exact ⟨x, hxX, hcfpf.2 x c _ hxc (hcfval x hxX)⟩
  have hbaseM : ((ZFSet.iUnion fun x : X ↦ {ZFSet.checkName one x.val}).prod pSet) ∈ M :=
    himgEq ▸ hrud.prod_mem (hM.zfRan_mem hcfM) hpSet
  refine (ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨x, hx, p, hp, hz, A, hxA, hpA⟩
      have hxM : x ∈ M := htr.mem_of_mem hXM hx
      have hcM : ZFSet.checkName one x ∈ M := hM.pfa_check_mem hone hxM
      have hpM : p ∈ M := htr.mem_of_mem hpSet hp
      have hAM : A ∈ M := pfa_pairR_mem htr (htr.mem_of_mem hFM hxA)
      exact ⟨⟨x, hxM⟩, hx, ⟨ZFSet.checkName one x, hcM⟩, hcfval x hx, ⟨p, hpM⟩, hp, hz,
        ⟨A, hAM⟩, hxA, hpA⟩
    · rintro ⟨x, hx, c, hxc, p, hp, hz, A, hxA, hpA⟩
      have hcEq : c.val = ZFSet.checkName one x.val := hcfpf.2 x.val c.val _ hxc (hcfval x.val hx)
      exact ⟨x.val, hx, p.val, hp, hcEq ▸ hz, A.val, hxA, hpA⟩) <|
    ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨X, hXM⟩).and <|
    ModelDef.ex <| (mDef_pairMem_const htr ⟨cf, hcfM⟩ 1 0).and <|
    ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).and <|
    ((uDef_isPair.toModelDef htr).relabel ![1, 0, 3]).and <|
    ModelDef.ex <| (mDef_pairMem_const htr ⟨F, hFM⟩ 3 0).and (ModelDef.of_mem 1 0)).sep_mem
      htr hM.satisfiesComprehension hbaseM

theorem nameVal_niceSubName_iff {one X pSet F : ZFSet.{u}} {G : Set ZFSet.{u}}
    (honeG : one ∈ G) (hGsub : ∀ p ∈ G, p ∈ pSet) {y : ZFSet.{u}} :
    y ∈ ZFSet.nameVal G (niceSubName one X pSet F) ↔
      y ∈ X ∧ ∃ A, ZFSet.pair y A ∈ F ∧ ∃ p ∈ A, p ∈ G := by
  rw [ZFSet.mem_nameVal_iff]
  constructor
  · rintro ⟨σ, p, hpG, hmem, rfl⟩
    obtain ⟨x, hx, p', _, hEq, A, hxA, hp'A⟩ := mem_niceSubName_iff.mp hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    rw [ZFSet.nameVal_checkName honeG]
    exact ⟨hx, A, hxA, p, hp'A, hpG⟩
  · rintro ⟨hyX, A, hyA, p, hpA, hpG⟩
    exact ⟨ZFSet.checkName one y, p, hpG,
      mem_niceSubName_iff.mpr ⟨y, hyX, p, hGsub p hpG, rfl, A, hyA, hpA⟩,
      ZFSet.nameVal_checkName honeG y⟩

/-- For any ground-model set `X ∈ M` and name `τ ∈ M`, there is a nice-name function
`F ∈ funcSpaceM M X (antichainsM M pSet leSet)` whose nice name evaluates to
`nameVal G τ ∩ X` in every `M`-generic extension `M[G]`. -/
theorem IsZFCModel.exists_niceSubName {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one X τ : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M) (hXM : X ∈ M) (hτM : τ ∈ M) :
    ∃ F ∈ funcSpaceM M X (antichainsM M pSet leSet),
      ∀ G : Set ZFSet.{u}, M.IsGenericFilter pSet leSet one G →
        ∀ y : ZFSet.{u}, y ∈ ZFSet.nameVal G (niceSubName one X pSet F) ↔
          y ∈ X ∧ y ∈ ZFSet.nameVal G τ := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hone : one ∈ M := htr.mem_of_mem hpSet hP.1
  have hAM : antichainsM M pSet leSet ∈ M := hzf.antichainsM_mem hpSet hleSet
  obtain ⟨cf, hcfM, hcfpf, _, hcfval⟩ := hzf.exists_checkName_func hone hXM
  let R : ZFSet.{u} → ZFSet.{u} → Prop := fun x A ↦
    ∃ c, ZFSet.pair x c ∈ cf ∧ IsModelAntichain pSet leSet A ∧
      (∀ p ∈ A, ForcesMem pSet leSet p c τ) ∧
      (∀ q ∈ pSet, ForcesMem pSet leSet q c τ → ∃ a ∈ A, IsModelCompat pSet leSet q a)
  have hFmem : ModelDef M 2 fun xs ↦ ForcesMem pSet leSet (xs 0).val (xs 1).val τ :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      ((((uDef_forcesMem.toModelDef hzf).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩).relabel
        ![1, 2, 0]).fix ⟨τ, hτM⟩
  have hComp : ModelDef M 2 fun xs ↦ IsModelCompat pSet leSet (xs 0).val (xs 1).val :=
    ModelDef.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]) <|
      ((uDef_isModelCompat.toModelDef htr).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩
  have hRdef : ModelDef M 2 fun xs ↦ R (xs 0).val (xs 1).val :=
    ModelDef.congr (fun xs ↦ by
      simp only [R, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      constructor
      · rintro ⟨c, hxc, hanti, h1, h2⟩
        refine ⟨⟨c, pfa_pairR_mem htr (htr.mem_of_mem hcfM hxc)⟩, hxc, hanti,
          fun p hp ↦ h1 p.val hp, fun q hq hf ↦ ?_⟩
        obtain ⟨a, ha, hc⟩ := h2 q.val hq hf
        exact ⟨⟨a, htr.mem_of_mem (xs 1).property ha⟩, ha, hc⟩
      · rintro ⟨c, hxc, hanti, h1, h2⟩
        refine ⟨c.val, hxc, hanti, fun p hp ↦ h1 ⟨p, htr.mem_of_mem (xs 1).property hp⟩ hp,
          fun q hq hf ↦ ?_⟩
        obtain ⟨a, ha, hc⟩ := h2 ⟨q, htr.mem_of_mem hpSet hq⟩ hq hf
        exact ⟨a.val, ha, hc⟩) <|
      ModelDef.ex <| (mDef_pairMem_const htr ⟨cf, hcfM⟩ 1 0).and <|
        ((((uDef_isModelAntichain.toModelDef htr).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩).relabel
          ![2]).and <|
        (ModelDef.all ((ModelDef.of_mem 0 3).imp (hFmem.relabel ![0, 1]))).and <|
        ModelDef.all ((ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).imp <|
          (hFmem.relabel ![0, 1]).imp <|
          ModelDef.ex ((ModelDef.of_mem 0 4).and (hComp.relabel ![1, 0])))
  have htot : ∀ x ∈ X, ∃ A ∈ antichainsM M pSet leSet, R x A := fun x hx ↦ by
    let c := ZFSet.checkName one x
    have hcM : c ∈ M := hzf.pfa_check_mem hone (htr.mem_of_mem hXM hx)
    let S := pSet.sep fun p ↦ ForcesMem pSet leSet p c τ
    have hSM : S ∈ M :=
      (ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]) <|
        ((hFmem.relabel ![1, 0]).fix ⟨c, hcM⟩)).sep_mem htr hzf.satisfiesComprehension hpSet
    obtain ⟨A, hAM, hAS, hAanti, hAmax⟩ :=
      hM.exists_maxAntichain_subset hP hpSet hleSet hSM ZFSet.sep_subset
    refine ⟨A, mem_antichainsM_iff.mpr ⟨hAM, hAanti⟩, c, hcfval x hx, hAanti,
      fun p hpA ↦ (ZFSet.mem_sep.mp (hAS hpA)).2,
      fun q hq hfor ↦ hAmax q (ZFSet.mem_sep.mpr ⟨hq, hfor⟩)⟩
  obtain ⟨F, hFM, hFFunc, hFSpec⟩ := hM.pfa_exists_choice hXM hAM hRdef htot
  refine ⟨F, mem_funcSpaceM_iff.mpr ⟨hFFunc, hFM⟩, fun G hG y ↦ ?_⟩
  rw [nameVal_niceSubName_iff hG.2.1 hG.1]
  constructor
  · rintro ⟨hyX, A, hyA, p, hpA, hpG⟩
    obtain ⟨c, hyc, _, h1, _⟩ := hFSpec y hyX A hyA
    have hcEq : c = ZFSet.checkName one y := hcfpf.2 y c _ hyc (hcfval y hyX)
    have hfor : ForcesMem pSet leSet p (ZFSet.checkName one y) τ := hcEq ▸ h1 p hpA
    have hmem := (pfaMem_truth_iff hzf hP hpSet hleSet hG
      (hzf.pfa_check_mem hone (htr.mem_of_mem hXM hyX)) hτM).mpr ⟨p, hpG, hfor⟩
    rw [ZFSet.nameVal_checkName hG.2.1] at hmem
    exact ⟨hyX, hmem⟩
  · rintro ⟨hyX, hyval⟩
    obtain ⟨A, hyA, _⟩ := hFFunc.2 y hyX
    have hAM' : A ∈ M := pfa_pairR_mem htr (htr.mem_of_mem hFM hyA)
    obtain ⟨c, hyc, hAanti, _, h2⟩ := hFSpec y hyX A hyA
    have hcEq : c = ZFSet.checkName one y := hcfpf.2 y c _ hyc (hcfval y hyX)
    have hcM : c ∈ M := pfa_pairR_mem htr (htr.mem_of_mem hcfM hyc)
    have hval' : ZFSet.nameVal G c ∈ ZFSet.nameVal G τ := by
      rw [hcEq, ZFSet.nameVal_checkName hG.2.1]; exact hyval
    obtain ⟨p₀, hp₀G, hp₀for⟩ := (pfaMem_truth_iff hzf hP hpSet hleSet hG hcM hτM).mp hval'
    let D := pSet.sep fun q ↦
      (∃ a ∈ A, ZFSet.pair q a ∈ leSet) ∨
      (∀ s ∈ pSet, ForcesMem pSet leSet s c τ → ¬ IsModelCompat pSet leSet q s)
    have hDM : D ∈ M :=
      (ModelDef.congr (fun xs ↦ by
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        refine or_congr
          ⟨fun ⟨a, ha, hqa⟩ ↦ ⟨⟨a, htr.mem_of_mem hAM' ha⟩, ha, hqa⟩,
           fun ⟨a, ha, hqa⟩ ↦ ⟨a.val, ha, hqa⟩⟩
          ⟨fun h s hs hf ↦ h s.val hs hf, fun h s hs hf ↦ h ⟨s, htr.mem_of_mem hpSet hs⟩ hs hf⟩) <|
        (ModelDef.ex ((ModelDef.of_mem_const 0 ⟨A, hAM'⟩).and
          (mDef_pairMem_const htr ⟨leSet, hleSet⟩ 1 0))).or <|
        ModelDef.all ((ModelDef.of_mem_const 0 ⟨pSet, hpSet⟩).imp <|
          ((hFmem.relabel ![1, 0]).fix ⟨c, hcM⟩ |>.relabel ![0]).imp
            (hComp.relabel ![1, 0]).not)).sep_mem htr hzf.satisfiesComprehension hpSet
    have hDdense : IsModelDenseSubset pSet leSet D := by
      refine ⟨ZFSet.sep_subset, fun r hr ↦ ?_⟩
      by_cases hex : ∃ s ∈ pSet, ForcesMem pSet leSet s c τ ∧ IsModelCompat pSet leSet r s
      · obtain ⟨s, _, hsfor, _, _, r₁, hr₁, hr₁r, hr₁s⟩ := hex
        have hr₁for : ForcesMem pSet leSet r₁ c τ := ForcesMem.mono hP hr₁ hr₁s hsfor
        obtain ⟨a, haA, _, _, r₂, hr₂, hr₂r₁, hr₂a⟩ := h2 r₁ hr₁ hr₁for
        exact ⟨r₂, ZFSet.mem_sep.mpr ⟨hr₂, .inl ⟨a, haA, hr₂a⟩⟩,
          hP.2.2.2.1 r₂ hr₂ r₁ hr₁ r hr hr₂r₁ hr₁r⟩
      · refine ⟨r, ZFSet.mem_sep.mpr ⟨hr, .inr fun s hs hsf hcomp ↦ hex ⟨s, hs, hsf, hcomp⟩⟩,
          hP.2.2.1 r hr⟩
    obtain ⟨q, hqG, hqD⟩ := hG.2.2.2.2 D hDM hDdense.1 hDdense.2
    rcases (ZFSet.mem_sep.mp hqD).2 with ⟨a, haA, hqa⟩ | hno
    · exact ⟨hyX, A, hyA, a, haA, hG.2.2.1 q hqG a (hAanti.1 haA) hqa⟩
    · obtain ⟨r, hrG, hrq, hrp₀⟩ := hG.2.2.2.1 q hqG p₀ hp₀G
      exact (hno p₀ (hG.1 p₀ hp₀G) hp₀for
        ⟨hG.1 q hqG, hG.1 p₀ hp₀G, r, hG.1 r hrG, hrq, hrp₀⟩).elim

/-- Canonical nice ordinal name `ordName one A h = {⟨η̌, a⟩ | a ∈ A, η ∈ h(a)}` determined by a
maximal antichain `A` and function `h : A → μ.toZFSet`. -/
noncomputable def ordName (one A h : ZFSet.{u}) : ZFSet.{u} :=
  ((ZFSet.iUnion fun η : ZFSet.sUnion (ZFSet.pfaRn h) ↦ {ZFSet.checkName one η.val}).prod A).sep
    fun z ↦ ∃ a ∈ A, ∃ α, ZFSet.pair a α ∈ h ∧ ∃ η ∈ α, z = ZFSet.pair (ZFSet.checkName one η) a

@[simp]
theorem mem_ordName_iff {one A h z : ZFSet.{u}} :
    z ∈ ordName one A h ↔
      ∃ a ∈ A, ∃ α, ZFSet.pair a α ∈ h ∧ ∃ η ∈ α, z = ZFSet.pair (ZFSet.checkName one η) a := by
  rw [ordName, ZFSet.mem_sep]
  refine ⟨fun h' ↦ h'.2, fun ⟨a, ha, α, haα, η, hηα, hz⟩ ↦
    ⟨hz ▸ ZFSet.pair_mem_prod.mpr
      ⟨ZFSet.mem_iUnion.mpr
        ⟨⟨η, ZFSet.mem_sUnion.mpr ⟨α, ZFSet.pfa_mem_ran_i.mpr ⟨a, haα⟩, hηα⟩⟩,
          ZFSet.mem_singleton.mpr rfl⟩, ha⟩, a, ha, α, haα, η, hηα, hz⟩⟩

theorem IsZFModel.ordName_mem {M : ZFClass.{u}} (hM : M.IsZFModel)
    {one A h : ZFSet.{u}} (hone : one ∈ M) (hAM : A ∈ M) (hhM : h ∈ M) :
    ordName one A h ∈ M := by
  let htr := hM.isTransitiveClass; let hrud := hM.isRudimentaryClosed
  let U := ZFSet.sUnion (ZFSet.pfaRn h)
  have hUM : U ∈ M := hrud.sUnion_mem (hM.zfRan_mem hhM)
  obtain ⟨cf, hcfM, hcfpf, hcfdom, hcfval⟩ := hM.exists_checkName_func hone hUM
  have himgEq : (ZFSet.iUnion fun η : U ↦ {ZFSet.checkName one η.val}) = ZFSet.pfaRn cf := by
    ext c
    simp only [ZFSet.mem_iUnion, ZFSet.mem_singleton, Subtype.exists, ZFSet.pfa_mem_ran_i]
    constructor
    · rintro ⟨η, hη, rfl⟩; exact ⟨η, hcfval η hη⟩
    · rintro ⟨η, hηc⟩
      have hηU : η ∈ U := hcfdom ▸ ZFSet.pfa_mem_dom_i.mpr ⟨c, hηc⟩
      exact ⟨η, hηU, hcfpf.2 η c _ hηc (hcfval η hηU)⟩
  have hbaseM : ((ZFSet.iUnion fun η : U ↦ {ZFSet.checkName one η.val}).prod A) ∈ M :=
    himgEq ▸ hrud.prod_mem (hM.zfRan_mem hcfM) hAM
  refine (ModelDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨a, ha, α, haα, η, hηα, hz⟩
      have haM : a ∈ M := htr.mem_of_mem hAM ha
      have hαM : α ∈ M := pfa_pairR_mem htr (htr.mem_of_mem hhM haα)
      have hηU : η ∈ U := ZFSet.mem_sUnion.mpr ⟨α, ZFSet.pfa_mem_ran_i.mpr ⟨a, haα⟩, hηα⟩
      have hηM : η ∈ M := htr.mem_of_mem hUM hηU
      exact ⟨⟨a, haM⟩, ha, ⟨α, hαM⟩, haα, ⟨η, hηM⟩, hηα,
        ⟨ZFSet.checkName one η, hM.pfa_check_mem hone hηM⟩, hcfval η hηU, hz⟩
    · rintro ⟨a, ha, α, haα, η, hηα, c, hηc, hz⟩
      have hηU : η.val ∈ U :=
        ZFSet.mem_sUnion.mpr ⟨α.val, ZFSet.pfa_mem_ran_i.mpr ⟨a.val, haα⟩, hηα⟩
      have hcEq : c.val = ZFSet.checkName one η.val := hcfpf.2 η.val c.val _ hηc (hcfval η.val hηU)
      exact ⟨a.val, ha, α.val, haα, η.val, hηα, hcEq ▸ hz⟩) <|
    ModelDef.ex <| (ModelDef.of_mem_const 0 ⟨A, hAM⟩).and <|
    ModelDef.ex <| (mDef_pairMem_const htr ⟨h, hhM⟩ 1 0).and <|
    ModelDef.ex <| (ModelDef.of_mem 0 1).and <|
    ModelDef.ex <| (mDef_pairMem_const htr ⟨cf, hcfM⟩ 1 0).and <|
      ((uDef_isPair.toModelDef htr).relabel ![0, 3, 4])).sep_mem
      htr hM.satisfiesComprehension hbaseM

/-- Each branch `a ∈ A` forces `ordName one A h` equal to `(h a)̌`. -/
theorem forcesEq_ordName_of_pair {pSet leSet one A h a α : ZFSet.{u}}
    (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hA : IsModelAntichain pSet leSet A) (hh : ZFSet.IsZFPartialFunc h)
    (haA : a ∈ A) (haα : ZFSet.pair a α ∈ h) :
    ForcesEq pSet leSet a (ordName one A h) (ZFSet.checkName one α) := by
  have hap : a ∈ pSet := hA.1 haA
  constructor
  · refine forcesSub_iff.mpr ⟨hap, fun π s hπs hs q hq hqa hqs ↦ ?_⟩
    obtain ⟨a', ha'A, α', ha'α', η, hηα', hEq⟩ := mem_ordName_iff.mp hπs
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    have hsEq : s = a := by
      by_contra hne
      exact hA.2 s ha'A a haA hne ⟨hA.1 ha'A, hap, q, hq, hqs, hqa⟩
    have hαEq : α' = α := hh.2 a α' α (hsEq ▸ ha'α') haα
    exact ⟨q, hq, hP.2.2.1 q hq, ZFSet.checkName one η, one,
      ZFSet.pfa_mem_check_iff.mpr ⟨η, hαEq ▸ hηα', rfl⟩, hP.1, hP.2.2.2.2 q hq,
      forcesSub_refl hP hq, forcesSub_refl hP hq⟩
  · refine forcesSub_iff.mpr ⟨hap, fun π s hπs _ q hq hqa _ ↦ ?_⟩
    obtain ⟨η, hηα, hEq⟩ := ZFSet.pfa_mem_check_iff.mp hπs
    obtain ⟨rfl, _⟩ := ZFSet.pair_injective hEq
    exact ⟨q, hq, hP.2.2.1 q hq, ZFSet.checkName one η, a,
      mem_ordName_iff.mpr ⟨a, haA, α, haα, η, hηα, rfl⟩, hap, hqa,
      forcesSub_refl hP hq, forcesSub_refl hP hq⟩

/-- Direct evaluation of `ordName one A h` when `a ∈ A ∩ G` and `⟨a, α⟩ ∈ h`. -/
theorem nameVal_ordName_eq {pSet leSet one A h a α : ZFSet.{u}} {G : Set ZFSet.{u}}
    (hG : IsModelAntichain pSet leSet A)
    (hGsub : ∀ p ∈ G, p ∈ pSet) (honeG : one ∈ G)
    (hGdir : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, ZFSet.pair r p ∈ leSet ∧ ZFSet.pair r q ∈ leSet)
    (hh : ZFSet.IsZFPartialFunc h) (haA : a ∈ A) (haG : a ∈ G) (haα : ZFSet.pair a α ∈ h) :
    ZFSet.nameVal G (ordName one A h) = α := by
  ext y
  rw [ZFSet.mem_nameVal_iff]
  constructor
  · rintro ⟨σ, p, hpG, hmem, rfl⟩
    obtain ⟨a', ha'A, α', ha'α', η, hηα', hEq⟩ := mem_ordName_iff.mp hmem
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    have hpEq : p = a := by
      by_contra hne
      obtain ⟨r, hrG, hrp, hra⟩ := hGdir p hpG a haG
      exact hG.2 p ha'A a haA hne ⟨hG.1 ha'A, hG.1 haA, r, hGsub r hrG, hrp, hra⟩
    have hαEq : α' = α := hh.2 a α' α (hpEq ▸ ha'α') haα
    rw [ZFSet.nameVal_checkName honeG]
    exact hαEq ▸ hηα'
  · intro hyα
    exact ⟨ZFSet.checkName one y, a, haG, mem_ordName_iff.mpr ⟨a, haA, α, haα, y, hyα, rfl⟩,
      ZFSet.nameVal_checkName honeG y⟩

/-- Every name `τ ∈ M` forced by `one` to belong to `μ̌` is forced equal to a canonical nice
ordinal name `ordName one A h` for a maximal antichain `A ∈ M` and function `h : A → μ.toZFSet`. -/
theorem IsZFCModel.exists_ordName {M : ZFClass.{u}} (hM : M.IsZFCModel)
    {pSet leSet one τ : ZFSet.{u}} (hP : ZFSet.IsZFForcingPoset pSet leSet one)
    (hpSet : pSet ∈ M) (hleSet : leSet ∈ M) (hτM : τ ∈ M)
    {μ : Ordinal.{u}} (hμM : μ.toZFSet ∈ M)
    (hfor : ForcesMem pSet leSet one τ (ZFSet.checkName one μ.toZFSet)) :
    ∃ A ∈ M, ∃ h ∈ M, IsModelMaxAntichain pSet leSet A ∧ ZFSet.IsFunc A μ.toZFSet h ∧
      ForcesEq pSet leSet one τ (ordName one A h) := by
  let hzf := hM.isZFModel; let htr := hzf.isTransitiveClass
  have hone : one ∈ M := htr.mem_of_mem hpSet hP.1
  obtain ⟨cf, hcfM, hcfpf, _, hcfval⟩ := hzf.exists_checkName_func hone hμM
  have hFeq : ModelDef M 2 fun xs ↦ ForcesEq pSet leSet (xs 0).val τ (xs 1).val :=
    ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) <|
      ((((uDef_forcesEq.toModelDef hzf).fix ⟨pSet, hpSet⟩).fix ⟨leSet, hleSet⟩).relabel
        ![1, 0, 2]).fix ⟨τ, hτM⟩
  let R : ZFSet.{u} → ZFSet.{u} → Prop := fun q α ↦
    ∃ c, ZFSet.pair α c ∈ cf ∧ ForcesEq pSet leSet q τ c
  have hRdef : ModelDef M 2 fun xs ↦ R (xs 0).val (xs 1).val :=
    ModelDef.congr (fun xs ↦ by
      simp only [R, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      exact ⟨fun ⟨c, hαc, hf⟩ ↦ ⟨⟨c, pfa_pairR_mem htr (htr.mem_of_mem hcfM hαc)⟩, hαc, hf⟩,
        fun ⟨c, hαc, hf⟩ ↦ ⟨c.val, hαc, hf⟩⟩) <|
      ModelDef.ex ((mDef_pairMem_const htr ⟨cf, hcfM⟩ 2 0).and (hFeq.relabel ![1, 0]))
  let D := pSet.sep fun q ↦ ∃ α ∈ μ.toZFSet, R q α
  have hDM : D ∈ M :=
    (ModelDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun ⟨α, hα, hR⟩ ↦ ⟨⟨α, htr.mem_of_mem hμM hα⟩, hα, hR⟩,
        fun ⟨α, hα, hR⟩ ↦ ⟨α.val, hα, hR⟩⟩) <|
      ModelDef.ex ((ModelDef.of_mem_const 0 ⟨μ.toZFSet, hμM⟩).and (hRdef.relabel ![1, 0]))).sep_mem
      htr hzf.satisfiesComprehension hpSet
  obtain ⟨A, hAM, hAD, hAanti, hAmax⟩ :=
    hM.exists_maxAntichain_subset hP hpSet hleSet hDM ZFSet.sep_subset
  have hAfull : IsModelMaxAntichain pSet leSet A := by
    refine ⟨hAanti, fun p hp ↦ ?_⟩
    obtain ⟨r, hr, hrp, α, hαμ, hEq⟩ := forcesMem_checkName_left hfor p hp (hP.2.2.2.2 p hp)
    have hrD : r ∈ D := ZFSet.mem_sep.mpr ⟨hr, α, hαμ, ZFSet.checkName one α, hcfval α hαμ, hEq⟩
    obtain ⟨a, haA, _, _, s, hs, hsr, hsa⟩ := hAmax r hrD
    exact ⟨a, haA, hp, hAanti.1 haA, s, hs, hP.2.2.2.1 s hs r hr p hp hsr hrp, hsa⟩
  have htot : ∀ a ∈ A, ∃ α ∈ μ.toZFSet, R a α := fun a haA ↦ (ZFSet.mem_sep.mp (hAD haA)).2
  obtain ⟨h, hhM, hhFunc, hhSpec⟩ := hM.pfa_exists_choice hAM hμM hRdef htot
  refine ⟨A, hAM, h, hhM, hAfull, hhFunc, forcesEq_of_dense hP hP.1 fun q hq _ ↦ ?_⟩
  obtain ⟨a, haA, _, _, r, hr, hrq, hra⟩ := hAfull.2 q hq
  obtain ⟨α, haα, _⟩ := hhFunc.2 a haA
  have hαμ : α ∈ μ.toZFSet := (ZFSet.pair_mem_prod.mp (hhFunc.1 haα)).2
  obtain ⟨c, hαc, haEq⟩ := hhSpec a haA α haα
  have hcEq : c = ZFSet.checkName one α := hcfpf.2 α c _ hαc (hcfval α hαμ)
  have h1 : ForcesEq pSet leSet r τ (ZFSet.checkName one α) :=
    ForcesEq.mono hP hr hra (hcEq ▸ haEq)
  have h2 : ForcesEq pSet leSet r (ordName one A h) (ZFSet.checkName one α) :=
    ForcesEq.mono hP hr hra (forcesEq_ordName_of_pair hP hAanti hhFunc.isZFPartialFunc haA haα)
  exact ⟨r, hr, hrq, ForcesEq.trans hP h1 h2.symm⟩

end NiceNames

end ZFClass

