module

public import PaperLib.SetTheory.IteratedProperForcing.StrongReflection

/-!
# Regular Cardinal $\aleph_0$-Powers from Martin's Maximum

This module proves in ZFC (formalized under standard Lean axioms) that Foreman–Magidor–Shelah's
Martin's Maximum
`Forcing.MartinsMaximum` implies $\lambda^{\aleph_0} = \lambda$ for every regular cardinal
$\lambda \ge \aleph_2$ (`Forcing.MartinsMaximum.pow_aleph0_eq_self_of_isRegular_of_mm`), following
Veličković (1992) and Foreman–Magidor–Shelah (1988) via Solovay splitting and the Strong
Reflection Principle (`PaperLib.SetTheory.IteratedProperForcing.StrongReflection`):

1. Given a regular cardinal $\lambda \ge \aleph_2$, a stationary partition $\omega_1 =
   \bigsqcup_{n \in \mathbb{N}} S_n$, and pairwise disjoint stationary sets
   $\langle E_\xi \rangle_{\xi < \lambda}$ inside $E_\omega^\lambda$, the family $S_f$ of
   countable subsets $x \subseteq \lambda$ with $x \cap \omega_1 = \delta \in S_n$ and
   $\sup x \in E_{f(n)}$ is projective stationary for every $f : \mathbb{N} \to \lambda$.
2. Applying `Forcing.strongReflectionPrinciple_of_martinsMaximum` to $S_f$ for non-constant $f$
   produces an ordinal $\beta_f < \lambda$ of cofinality $\omega_1$ whose canonical continuous
   cofinal $\omega_1$-sequence uniquely recovers $f$ via stationarity of
   $\{\alpha \in S_n : g_{\beta_f}(\alpha) \in E_\xi\}$.
3. Combining the resulting injection on non-constant functions with constant evaluation yields an
   injection $(\mathbb{N} \to \lambda) \hookrightarrow \lambda \oplus \lambda$, hence
   $\lambda^{\aleph_0} = \lambda$.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal Ordinal Set

namespace Forcing

section RegularPowerCoding

private abbrev Ω₁ := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType

private noncomputable def zeroToType' {θ : Cardinal.{u}} (hθ : θ.IsRegular) : θ.ord.ToType :=
  Ordinal.ToType.mk ⟨0, (isSuccLimit_ord hθ.aleph0_le).bot_lt⟩

private noncomputable def succToType' {θ : Cardinal.{u}} (hθ : θ.IsRegular)
    (a : θ.ord.ToType) : θ.ord.ToType :=
  let o := ((Ordinal.ToType.mk (o := θ.ord)).symm a).val
  have ho : o < θ.ord := ((Ordinal.ToType.mk (o := θ.ord)).symm a).property
  Ordinal.ToType.mk ⟨o + 1, (isSuccLimit_ord hθ.aleph0_le).add_one_lt ho⟩

private lemma lt_succToType' {θ : Cardinal.{u}} (hθ : θ.IsRegular) (a : θ.ord.ToType) :
    a < succToType' hθ a := by
  rw [← (Ordinal.ToType.mk (o := θ.ord)).symm.lt_iff_lt]
  dsimp only [succToType']
  rw [OrderIso.symm_apply_apply]
  exact Subtype.mk_lt_mk.mpr (Order.lt_succ _)

private noncomputable def succΩ₁' (a : Ω₁.{u}) : Ω₁.{u} :=
  succToType' Cardinal.isRegular_aleph_one a

private lemma lt_succΩ₁' (a : Ω₁.{u}) : a < succΩ₁' a :=
  lt_succToType' Cardinal.isRegular_aleph_one a

private lemma omegaOneEquivIio_val' (a : Ω₁.{u}) :
    (omegaOneEquivIio a).val =
      ((Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm a).val := rfl

private lemma omegaOneEquivIio_succ' (z : Ω₁.{u}) :
    (omegaOneEquivIio (succΩ₁' z)).val = (omegaOneEquivIio z).val + 1 := by
  rw [omegaOneEquivIio_val', omegaOneEquivIio_val']
  dsimp only [succΩ₁', succToType']
  rw [OrderIso.symm_apply_apply]

private noncomputable def lubOfBounded' {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {U : Set α} (hU : ∃ b : α, ∀ a ∈ U, a ≤ b) : α :=
  WellFounded.min wellFounded_lt {b | ∀ a ∈ U, a ≤ b} hU

private lemma isLUB_lubOfBounded' {α : Type u} [LinearOrder α] [WellFoundedLT α]
    {U : Set α} (hU : ∃ b : α, ∀ a ∈ U, a ≤ b) :
    IsLUB U (lubOfBounded' hU) :=
  ⟨WellFounded.min_mem wellFounded_lt {b | ∀ a ∈ U, a ≤ b} hU,
   fun _ hu ↦ not_lt.mp fun hlt ↦ WellFounded.not_lt_min wellFounded_lt {b | ∀ a ∈ U, a ≤ b} hu hlt⟩

private lemma aleph_one_lt_of_aleph_two_le {lam : Cardinal.{u}} (h2 : Cardinal.aleph 2 ≤ lam) :
    (Cardinal.aleph 1 : Cardinal.{u}) < lam :=
  (Cardinal.aleph_lt_aleph.mpr (by norm_num : (1 : Ordinal.{u}) < 2)).trans_le h2

private lemma aleph0_lt_of_aleph_two_le {lam : Cardinal.{u}} (h2 : Cardinal.aleph 2 ≤ lam) :
    (ℵ₀ : Cardinal.{u}) < lam :=
  Cardinal.aleph0_lt_aleph_one.trans (aleph_one_lt_of_aleph_two_le h2)

/-- Canonical order embedding of `Ω₁` into `lam.ord.ToType` for `lam ≥ ℵ₂`. -/
private noncomputable def omegaOneEmb {lam : Cardinal.{u}} (h2 : Cardinal.aleph 2 ≤ lam) :
    Ω₁.{u} ↪o lam.ord.ToType :=
  have hord : (Cardinal.aleph 1 : Cardinal.{u}).ord < lam.ord :=
    Cardinal.ord_lt_ord.mpr (aleph_one_lt_of_aleph_two_le h2)
  { toFun := fun α ↦
      Ordinal.ToType.mk
        ⟨((Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm α).val,
         lt_trans
           (Set.mem_Iio.mp
             ((Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm α).property)
           hord⟩
    inj' := fun α β h ↦ by
      have h1 := congrArg (fun x ↦ ((Ordinal.ToType.mk (o := lam.ord)).symm x).val) h
      simp only [OrderIso.symm_apply_apply] at h1
      exact (Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm.injective
        (Subtype.ext h1)
    map_rel_iff' := fun {α β} ↦
      (Ordinal.ToType.mk (o := lam.ord)).le_iff_le.trans <|
        Subtype.mk_le_mk.trans <|
          (Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm.le_iff_le }

/-- Explicit strict upper bound `ω₁` of `Set.range (omegaOneEmb h2)` inside `lam.ord.ToType`. -/
private noncomputable def omegaOneBound {lam : Cardinal.{u}} (h2 : Cardinal.aleph 2 ≤ lam) :
    lam.ord.ToType :=
  Ordinal.ToType.mk ⟨(Cardinal.aleph 1 : Cardinal.{u}).ord,
    Cardinal.ord_lt_ord.mpr (aleph_one_lt_of_aleph_two_le h2)⟩

private lemma omegaOneEmb_lt_bound {lam : Cardinal.{u}} (h2 : Cardinal.aleph 2 ≤ lam)
    (α : Ω₁.{u}) : omegaOneEmb h2 α < omegaOneBound h2 :=
  (Ordinal.ToType.mk (o := lam.ord)).lt_iff_lt.mpr <| Subtype.mk_lt_mk.mpr <|
    Set.mem_Iio.mp ((Ordinal.ToType.mk (o :=
        (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm α).property

/-- Coding family $S_f \subseteq [\lambda]^{\le\omega}$ associated to `f : ℕ → lam.ord.ToType`,
a stationary partition `S_nat` of `Ω₁`, and pairwise disjoint stationary sets `E_lam` in
`cofinalOmegaSet lam`. -/
private def codingSet {lam : Cardinal.{u}} (h2 : Cardinal.aleph 2 ≤ lam)
    (S_nat : ℕ → Set Ω₁.{u}) (E_lam : lam.ord.ToType → Set lam.ord.ToType)
    (f : ℕ → lam.ord.ToType) : Set (CountableSubset lam.ord.ToType) :=
  {x | ∃ δ : Ω₁.{u}, omegaOneEmb h2 ⁻¹' (x : Set lam.ord.ToType) = Set.Iio δ ∧
    ∃ n : ℕ, δ ∈ S_nat n ∧ ∃ η ∈ E_lam (f n), IsLUB (x : Set lam.ord.ToType) η}

private lemma isStationary_inter_exists_nat {S_nat : ℕ → Set Ω₁.{u}}
    (hcov : (⋃ n : ℕ, S_nat n) = Set.univ) {T : Set Ω₁.{u}} (hT : IsStationary T) :
    ∃ n : ℕ, IsStationary (T ∩ S_nat n) := by
  by_contra! hall
  have hcof := Order.cof_aleph_one_ord_toType_ne_aleph0
  have hmem : ∀ n : ℕ, (T ∩ S_nat n)ᶜ ∈ Order.clubFilter Ω₁.{u} hcof := fun n ↦ by
    by_contra hnot
    exact hall n ((Order.isStationary_iff_compl_notMem_clubFilter hcof).mpr hnot)
  have hnat_lt : Cardinal.lift.{u, 0} (#ℕ) < Cardinal.lift.{0, u} (Order.cof Ω₁.{u}) := by
    rw [Ordinal.cof_toType, Cardinal.isRegular_aleph_one.cof_ord, Cardinal.mk_nat,
      Cardinal.lift_aleph0, Cardinal.lift_id']
    exact Cardinal.aleph0_lt_aleph_one
  have hinter : (⋂ n : ℕ, (T ∩ S_nat n)ᶜ) ∈ Order.clubFilter Ω₁.{u} hcof :=
    Order.isFineNormal_clubFilter_aleph_one.iInter_mem hnat_lt hmem
  have hEq : (⋂ n : ℕ, (T ∩ S_nat n)ᶜ) = Tᶜ := by
    ext α
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff, not_and]
    refine ⟨fun h hαT ↦ ?_, fun h _ hαT _ ↦ h hαT⟩
    have hmemU : α ∈ ⋃ n : ℕ, S_nat n := hcov.symm ▸ trivial
    obtain ⟨n, hαn⟩ := Set.mem_iUnion.mp hmemU
    exact h n hαT hαn
  exact ((Order.isStationary_iff_compl_notMem_clubFilter hcof).mp hT) (hEq ▸ hinter)

private lemma isProjectiveStationary_codingSet {lam : Cardinal.{u}} (hreg : lam.IsRegular)
    (h2 : Cardinal.aleph 2 ≤ lam) {S_nat : ℕ → Set Ω₁.{u}}
    (hS_cov : (⋃ n : ℕ, S_nat n) = Set.univ)
    {E_lam : lam.ord.ToType → Set lam.ord.ToType}
    (hE_sub : ∀ ξ, E_lam ξ ⊆ cofinalOmegaSet lam) (hE_stat : ∀ ξ, IsStationary (E_lam ξ))
    (f : ℕ → lam.ord.ToType) :
    IsProjectiveStationary (omegaOneEmb h2) (codingSet h2 S_nat E_lam f) := by
  classical
  have hgt : ℵ₀ < lam := aleph0_lt_of_aleph_two_le h2
  intro T hT 𝒞 h𝒞
  obtain ⟨n, hTn_stat⟩ := isStationary_inter_exists_nat hS_cov hT
  obtain ⟨h, hh𝒞⟩ := CountableSubset.exists_skolemClosedSet_subset_of_isClub h𝒞
  let K : Set lam.ord.ToType :=
    {η | omegaOneBound h2 ≤ η ∧ ∀ u : List lam.ord.ToType,
      (∀ z ∈ u, z < η) → ∀ w ∈ h u, w < η}
  have hK_club : IsClub K := by
    refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun {t} ht htne {η} hηlub ↦ ?_, fun η₀ ↦ ?_⟩
    · by_cases hηt : η ∈ t
      · exact ht hηt
      · obtain ⟨y₀, hy₀t⟩ := htne
        refine ⟨(ht hy₀t).1.trans (hηlub.1 hy₀t), fun u hu ↦ ?_⟩
        have hlist : ∀ v : List lam.ord.ToType, (∀ z ∈ v, z < η) →
            ∃ y ∈ t, ∀ z ∈ v, z < y := by
          intro v
          induction v with
          | nil => intro _; exact ⟨y₀, hy₀t, by simp⟩
          | cons a as ih =>
            intro hv
            obtain ⟨y₁, hy₁t, hy₁⟩ := ih fun z hz ↦ hv z (List.mem_cons_of_mem a hz)
            have ha : a < η := hv a List.mem_cons_self
            have hnot : ¬ ∀ y ∈ t, y ≤ a := fun hub ↦ ha.not_ge (hηlub.2 hub)
            push Not at hnot
            obtain ⟨y₂, hy₂t, hay₂⟩ := hnot
            refine ⟨max y₁ y₂, ?_, fun z hz ↦ ?_⟩
            · rcases le_total y₁ y₂ with hle | hle
              · rwa [max_eq_right hle]
              · rwa [max_eq_left hle]
            · rcases List.mem_cons.mp hz with rfl | hzas
              · exact hay₂.trans_le (le_max_right _ _)
              · exact (hy₁ z hzas).trans_le (le_max_left _ _)
        obtain ⟨y, hyt, hyu⟩ := hlist u hu
        exact fun w hw ↦ ((ht hyt).2 u hyu w hw).trans_le (hηlub.1 hyt)
    · have hstep_ex : ∀ γ : lam.ord.ToType, ∃ v : lam.ord.ToType,
          γ < v ∧ ∀ u : List lam.ord.ToType, (∀ z ∈ u, z < γ) → ∀ w ∈ h u, w < v := by
        intro γ
        let U : Set lam.ord.ToType :=
          ⋃ u : List (Set.Iio γ), (h (u.map Subtype.val) : Set lam.ord.ToType)
        have hU_lt : #U < lam := by
          calc #U ≤ Cardinal.sum fun u : List (Set.Iio γ) ↦
                #(h (u.map Subtype.val) : Set lam.ord.ToType) := Cardinal.mk_iUnion_le_sum_mk
            _ ≤ Cardinal.sum fun _ : List (Set.Iio γ) ↦ (ℵ₀ : Cardinal.{u}) :=
                Cardinal.sum_le_sum _ _ fun u ↦
                  Cardinal.le_aleph0_iff_set_countable.mpr (CountableSubset.countable_coe _)
            _ = #(List (Set.Iio γ)) * ℵ₀ := by rw [Cardinal.sum_const]; simp
            _ ≤ max ℵ₀ #(Set.Iio γ) * ℵ₀ :=
                mul_le_mul_of_nonneg_right (Cardinal.mk_list_le_max _)
                  (zero_le : (0 : Cardinal.{u}) ≤ _)
            _ < lam :=
                Cardinal.mul_lt_of_lt hreg.aleph0_le (max_lt hgt (mk_Iio_toType_lt γ)) hgt
        obtain ⟨v, hv⟩ := exists_gt_of_mk_lt_regular hreg hU_lt
        refine ⟨succToType' hreg (max γ v), (le_max_left _ _).trans_lt (lt_succToType' hreg _),
          fun u hu w hw ↦ ?_⟩
        have hu_lift : ∀ l : List lam.ord.ToType, (∀ z ∈ l, z < γ) →
            ∃ u' : List (Set.Iio γ), u'.map Subtype.val = l := by
          intro l
          induction l with
          | nil => intro _; exact ⟨[], rfl⟩
          | cons a as ih =>
            intro hl
            obtain ⟨as', has'⟩ := ih fun z hz ↦ hl z (List.mem_cons_of_mem a hz)
            exact ⟨⟨a, hl a List.mem_cons_self⟩ :: as', congrArg (a :: ·) has'⟩
        obtain ⟨u', rfl⟩ := hu_lift u hu
        have hwU : w ∈ U := Set.mem_iUnion.mpr ⟨u', hw⟩
        exact ((hv w hwU).trans_le (le_max_right γ v)).trans (lt_succToType' hreg _)
      choose step hstep_gt hstep_cl using hstep_ex
      let γseq : ℕ → lam.ord.ToType := Nat.rec (max η₀ (omegaOneBound h2)) fun _ cur ↦ step cur
      have hγ_strict : StrictMono γseq := strictMono_nat_of_lt_succ fun k ↦ hstep_gt (γseq k)
      obtain ⟨ub, hub⟩ := exists_gt_of_countable_regular hreg hgt (Set.countable_range γseq)
      have hbd : ∃ b : lam.ord.ToType, ∀ a ∈ Set.range γseq, a ≤ b :=
        ⟨ub, fun a ha ↦ (hub a ha).le⟩
      let η : lam.ord.ToType := lubOfBounded' hbd
      have hηlub : IsLUB (Set.range γseq) η := isLUB_lubOfBounded' hbd
      refine ⟨η, ⟨(le_max_right η₀ _).trans (hηlub.1 ⟨0, rfl⟩), fun u hu w hw ↦ ?_⟩,
        (le_max_left η₀ _).trans (hηlub.1 ⟨0, rfl⟩)⟩
      have hlist : ∀ v : List lam.ord.ToType, (∀ z ∈ v, z < η) →
          ∃ k : ℕ, ∀ z ∈ v, z < γseq k := by
        intro v
        induction v with
        | nil => intro _; exact ⟨0, by simp⟩
        | cons a as ih =>
          intro hv
          obtain ⟨k₁, hk₁⟩ := ih fun z hz ↦ hv z (List.mem_cons_of_mem a hz)
          have ha : a < η := hv a List.mem_cons_self
          have hnot : ¬ ∀ y ∈ Set.range γseq, y ≤ a := fun hub' ↦ ha.not_ge (hηlub.2 hub')
          push Not at hnot
          obtain ⟨_, ⟨k₂, rfl⟩, hak₂⟩ := hnot
          refine ⟨max k₁ k₂, fun z hz ↦ ?_⟩
          rcases List.mem_cons.mp hz with rfl | hzas
          · exact hak₂.trans_le (hγ_strict.monotone (le_max_right k₁ k₂))
          · exact (hk₁ z hzas).trans_le (hγ_strict.monotone (le_max_left k₁ k₂))
      obtain ⟨k, hk⟩ := hlist u hu
      exact (hstep_cl (γseq k) u hk w hw).trans_le (hηlub.1 ⟨k + 1, rfl⟩)
  obtain ⟨η, hηE, hηK⟩ := hE_stat (f n) hK_club
  obtain ⟨γ, hγ_strict, hγ_lub⟩ := hE_sub (f n) hηE
  have hγ_lt : ∀ k : ℕ, γ k < η := fun k ↦
    (hγ_strict (Nat.lt_succ_self k)).trans_le (hγ_lub.1 ⟨k + 1, rfl⟩)
  have hcl_lt : ∀ a : CountableSubset lam.ord.ToType, (∀ z ∈ a, z < η) →
      ∀ z ∈ CountableSubset.skolemClosure h a, z < η := by
    intro a ha z hz
    rw [CountableSubset.skolemClosure_def] at hz
    obtain ⟨k, hk⟩ := CountableSubset.mem_omegaSup_iff.mp hz
    have hiter : ∀ m : ℕ, ∀ w ∈ (CountableSubset.skolemStep h)^[m] a, w < η := by
      intro m
      induction m with
      | zero => exact ha
      | succ m ih =>
        intro w hw
        rw [Function.iterate_succ_apply'] at hw
        rcases CountableSubset.mem_skolemStep_iff.mp hw with hwm | ⟨u, hu, hwh⟩
        · exact ih w hwm
        · exact hηK.2 u (fun y hy ↦ ih y (hu y hy)) w hwh
    exact hiter k z hk
  let base : CountableSubset lam.ord.ToType := ⟨Set.range γ, Set.countable_range γ⟩
  have hbase_lt : ∀ z ∈ base, z < η := by rintro _ ⟨k, rfl⟩; exact hγ_lt k
  let e := omegaOneEquivIio.{u}
  let chain : Ordinal.{u} → CountableSubset lam.ord.ToType := fun o ↦
    Ordinal.limitRecOn o (CountableSubset.skolemClosure h base)
      (fun β ih ↦
        if hβ : β < Ordinal.omega 1 then
          CountableSubset.skolemClosure h
            (ih ⊔ CountableSubset.singleton (omegaOneEmb h2 (e.symm ⟨β, hβ⟩)))
        else ih)
      (fun o _ ih ↦
        if ho : o < Ordinal.omega 1 then
          ⟨⋃ β : Set.Iio o, (ih β.val β.property : Set lam.ord.ToType),
            have : Countable (Set.Iio o) :=
              Set.countable_coe_iff.mpr (Cardinal.countable_Iio_of_lt_omega_one ho)
            Set.countable_iUnion fun β ↦ (ih β.val β.property).countable'⟩
        else CountableSubset.skolemClosure h base)
  have hchain_zero : chain 0 = CountableSubset.skolemClosure h base := by simp [chain]
  have hchain_succ : ∀ {β : Ordinal.{u}} (hβ : β < Ordinal.omega 1),
      chain (β + 1) = CountableSubset.skolemClosure h
        (chain β ⊔ CountableSubset.singleton (omegaOneEmb h2 (e.symm ⟨β, hβ⟩))) := by
    intro β hβ
    simp only [chain, Ordinal.limitRecOn_add_one, hβ, ↓reduceDIte]
  have hchain_lim : ∀ {o : Ordinal.{u}}, Order.IsSuccLimit o → o < Ordinal.omega 1 →
      ∀ z : lam.ord.ToType, z ∈ chain o ↔ ∃ β < o, z ∈ chain β := by
    intro o ho holt z
    simp only [chain, Ordinal.limitRecOn_limit _ _ _ _ ho, holt, ↓reduceDIte]
    change z ∈ ⋃ β : Set.Iio o, (chain β.val : Set lam.ord.ToType) ↔ ∃ β < o, z ∈ chain β
    simp [Set.mem_iUnion]
  have hchain_mono : ∀ {o₁ o₂ : Ordinal.{u}}, o₁ ≤ o₂ → o₂ < Ordinal.omega 1 →
      chain o₁ ≤ chain o₂ := by
    intro o₁ o₂ h12 ho₂
    induction o₂ using Ordinal.limitRecOn with
    | zero => exact (le_antisymm h12 (zero_le (a := o₁))) ▸ le_rfl
    | add_one β ih =>
      rcases h12.eq_or_lt with rfl | hlt
      · exact le_rfl
      · have hle : o₁ ≤ β := Order.lt_succ_iff.mp (Order.succ_eq_add_one β ▸ hlt)
        have hβ : β < Ordinal.omega 1 := (Order.lt_succ β).trans ho₂
        rw [hchain_succ hβ]
        exact (ih hle hβ).trans (le_sup_left.trans (CountableSubset.le_skolemClosure h _))
    | limit o ho _ =>
      rcases h12.eq_or_lt with rfl | hlt
      · exact le_rfl
      · intro z hz
        exact (hchain_lim ho ho₂ z).mpr ⟨o₁, hlt, hz⟩
  have hchain_lt : ∀ {o : Ordinal.{u}}, o < Ordinal.omega 1 → ∀ z ∈ chain o, z < η := by
    intro o ho
    induction o using Ordinal.limitRecOn with
    | zero => rw [hchain_zero]; exact hcl_lt base hbase_lt
    | add_one β ih =>
      have hβ : β < Ordinal.omega 1 := (Order.lt_succ β).trans ho
      rw [hchain_succ hβ]
      refine hcl_lt _ fun z hz ↦ ?_
      rcases CountableSubset.mem_sup_iff.mp hz with hzβ | hzs
      · exact ih hβ z hzβ
      · rw [CountableSubset.mem_singleton_iff.mp hzs]
        exact (omegaOneEmb_lt_bound h2 _).trans_le hηK.1
    | limit o hlim ih =>
      intro z hz
      obtain ⟨β, hβo, hzβ⟩ := (hchain_lim hlim ho z).mp hz
      exact ih β hβo (hβo.trans ho) z hzβ
  have hchain_cl : ∀ {o : Ordinal.{u}}, o < Ordinal.omega 1 →
      chain o ∈ CountableSubset.skolemClosedSet h := by
    intro o ho
    induction o using Ordinal.limitRecOn with
    | zero => rw [hchain_zero]; exact CountableSubset.skolemClosure_mem_skolemClosedSet h base
    | add_one β _ =>
      have hβ : β < Ordinal.omega 1 := (Order.lt_succ β).trans ho
      rw [hchain_succ hβ]
      exact CountableSubset.skolemClosure_mem_skolemClosedSet h _
    | limit o hlim ih =>
      intro u hu
      have hlist : ∀ v : List lam.ord.ToType, (∀ z ∈ v, z ∈ chain o) →
          ∃ β < o, ∀ z ∈ v, z ∈ chain β := by
        intro v
        induction v with
        | nil => intro _; exact ⟨0, hlim.bot_lt, by simp⟩
        | cons a as ihl =>
          intro hv
          obtain ⟨β₁, hβ₁o, hβ₁⟩ := ihl fun z hz ↦ hv z (List.mem_cons_of_mem a hz)
          obtain ⟨β₂, hβ₂o, hβ₂⟩ := (hchain_lim hlim ho a).mp (hv a List.mem_cons_self)
          refine ⟨max β₁ β₂, max_lt hβ₁o hβ₂o, fun z hz ↦ ?_⟩
          rcases List.mem_cons.mp hz with rfl | hzas
          · exact hchain_mono (le_max_right _ _) ((max_lt hβ₁o hβ₂o).trans ho) hβ₂
          · exact hchain_mono (le_max_left _ _) ((max_lt hβ₁o hβ₂o).trans ho) (hβ₁ z hzas)
      obtain ⟨β, hβo, hβu⟩ := hlist u hu
      exact (ih β hβo (hβo.trans ho) u hβu).trans (hchain_mono hβo.le ho)
  let x (α : Ω₁.{u}) : CountableSubset lam.ord.ToType := chain (e α).val
  have hx_mono : Monotone x := fun α β hαβ ↦
    hchain_mono (Subtype.coe_le_coe.mpr (e.monotone hαβ)) (e β).property
  have hx_cont : ∀ δ : Ω₁.{u}, Order.IsLimitElement δ → ∀ z : lam.ord.ToType,
      z ∈ x δ ↔ ∃ α < δ, z ∈ x α := fun δ hδlim z ↦ by
    have hlim' : Order.IsSuccLimit (e δ).val := (isLimitElement_iff_isSuccLimit δ).mp hδlim
    rw [show x δ = chain (e δ).val from rfl, hchain_lim hlim' (e δ).property z]
    refine ⟨fun ⟨β, hβδ, hz⟩ ↦ ?_, fun ⟨α, hαδ, hz⟩ ↦
      ⟨(e α).val, Subtype.coe_lt_coe.mpr (e.strictMono hαδ), hz⟩⟩
    let α : Ω₁.{u} := e.symm ⟨β, hβδ.trans (e δ).property⟩
    have hαδ : α < δ := by
      rw [← e.lt_iff_lt, e.apply_symm_apply]
      exact Subtype.mk_lt_mk.mpr hβδ
    refine ⟨α, hαδ, ?_⟩
    simpa [x, α, e.apply_symm_apply] using hz
  have hx_cov : ∀ α : Ω₁.{u}, ∃ β : Ω₁.{u}, omegaOneEmb h2 α ∈ x β := fun α ↦ by
    refine ⟨succΩ₁' α, ?_⟩
    change omegaOneEmb h2 α ∈ chain (e (succΩ₁' α)).val
    rw [omegaOneEquivIio_succ' α, hchain_succ (e α).property]
    refine CountableSubset.le_skolemClosure h _ (CountableSubset.mem_sup_iff.mpr (Or.inr ?_))
    have hEq : e.symm ⟨(e α).val, (e α).property⟩ = α := e.symm_apply_apply α
    exact CountableSubset.mem_singleton_iff.mpr (by rw [hEq])
  have hD₁ : IsClub {δ : Ω₁.{u} | omegaOneEmb h2 ⁻¹' (x δ : Set lam.ord.ToType) = Set.Iio δ} :=
    isClub_preimage_eq_Iio_of_continuous_chain (omegaOneEmb h2).injective hx_mono hx_cont hx_cov
  obtain ⟨δ, ⟨hδT, hδSn⟩, hδD₁⟩ := hTn_stat hD₁
  have hxδ_lub : IsLUB (x δ : Set lam.ord.ToType) η := by
    refine ⟨fun z hz ↦ (hchain_lt (e δ).property z hz).le, fun u hu ↦ hγ_lub.2 ?_⟩
    rintro _ ⟨k, rfl⟩
    have hmem0 : γ k ∈ chain 0 := by
      rw [hchain_zero]
      exact CountableSubset.le_skolemClosure h base ⟨k, rfl⟩
    exact hu (hchain_mono (zero_le : (0 : Ordinal.{u}) ≤ _) (e δ).property hmem0)
  exact ⟨x δ, ⟨⟨δ, hδD₁, n, hδSn, η, hηE, hxδ_lub⟩, δ, hδT, hδD₁⟩, hh𝒞 (hchain_cl (e δ).property)⟩

/-- Property of `β : lam.ord.ToType` admitting a continuous monotone strictly-below cofinal
`Ω₁`-sequence. -/
private def HasOmegaOneCofSeq {lam : Cardinal.{u}} (β : lam.ord.ToType) : Prop :=
  ∃ g : Ω₁.{u} → lam.ord.ToType,
    Monotone g ∧ (∀ α, g α < β) ∧ IsLUB (Set.range g) β ∧
    ∀ δ : Ω₁.{u}, Order.IsLimitElement δ → IsLUB (g '' Set.Iio δ) (g δ)

/-- Club back-and-forth lemma: any two continuous monotone cofinal `Ω₁`-sequences converging to the
same `β` agree on a club in `Ω₁`. -/
private lemma isClub_eq_of_hasOmegaOneCofSeq {lam : Cardinal.{u}} {β : lam.ord.ToType}
    {g₁ g₂ : Ω₁.{u} → lam.ord.ToType}
    (hm₁ : Monotone g₁) (hlt₁ : ∀ α, g₁ α < β) (hlub₁ : IsLUB (Set.range g₁) β)
    (hc₁ : ∀ δ, Order.IsLimitElement δ → IsLUB (g₁ '' Set.Iio δ) (g₁ δ))
    (hm₂ : Monotone g₂) (hlt₂ : ∀ α, g₂ α < β) (hlub₂ : IsLUB (Set.range g₂) β)
    (hc₂ : ∀ δ, Order.IsLimitElement δ → IsLUB (g₂ '' Set.Iio δ) (g₂ δ)) :
    IsClub {α : Ω₁.{u} | g₁ α = g₂ α} := by
  refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun {t} ht htne {δ} hδlub ↦ ?_, fun α₀ ↦ ?_⟩
  · by_cases hδt : δ ∈ t
    · exact ht hδt
    · obtain ⟨y₀, hy₀⟩ := htne
      have hδlim : Order.IsLimitElement δ := by
        refine ⟨⟨y₀, lt_of_le_of_ne (hδlub.1 hy₀) fun h ↦ hδt (h ▸ hy₀)⟩, fun z hz ↦ ?_⟩
        have hnot : ¬ ∀ y ∈ t, y ≤ z := fun hub ↦ hz.not_ge (hδlub.2 hub)
        push Not at hnot
        obtain ⟨y, hyt, hzy⟩ := hnot
        exact ⟨y, hzy, lt_of_le_of_ne (hδlub.1 hyt) fun h ↦ hδt (h ▸ hyt)⟩
      refine le_antisymm ((hc₁ δ hδlim).2 ?_) ((hc₂ δ hδlim).2 ?_)
      · rintro _ ⟨α, hαδ, rfl⟩
        have hnot : ¬ ∀ y ∈ t, y ≤ α := fun hub ↦ hαδ.not_ge (hδlub.2 hub)
        push Not at hnot
        obtain ⟨y, hyt, hαy⟩ := hnot
        exact (hm₁ hαy.le).trans ((ht hyt).le.trans (hm₂ (hδlub.1 hyt)))
      · rintro _ ⟨α, hαδ, rfl⟩
        have hnot : ¬ ∀ y ∈ t, y ≤ α := fun hub ↦ hαδ.not_ge (hδlub.2 hub)
        push Not at hnot
        obtain ⟨y, hyt, hαy⟩ := hnot
        exact (hm₂ hαy.le).trans ((ht hyt).symm.le.trans (hm₁ (hδlub.1 hyt)))
  · have hto₂ : ∀ α : Ω₁.{u}, ∃ γ : Ω₁.{u}, g₁ α < g₂ γ := fun α ↦ by
      have hnot : ¬ ∀ y ∈ Set.range g₂, y ≤ g₁ α := fun hub ↦ (hlt₁ α).not_ge (hlub₂.2 hub)
      push Not at hnot
      obtain ⟨_, ⟨γ, rfl⟩, hlt⟩ := hnot
      exact ⟨γ, hlt⟩
    have hto₁ : ∀ α : Ω₁.{u}, ∃ γ : Ω₁.{u}, g₂ α < g₁ γ := fun α ↦ by
      have hnot : ¬ ∀ y ∈ Set.range g₁, y ≤ g₂ α := fun hub ↦ (hlt₂ α).not_ge (hlub₁.2 hub)
      push Not at hnot
      obtain ⟨_, ⟨γ, rfl⟩, hlt⟩ := hnot
      exact ⟨γ, hlt⟩
    choose to₂ hto₂_spec using hto₂
    choose to₁ hto₁_spec using hto₁
    let step (α : Ω₁.{u}) : Ω₁.{u} := succΩ₁' (max α (max (to₁ α) (to₂ α)))
    have hstep_gt : ∀ α, α < step α := fun α ↦ (le_max_left _ _).trans_lt (lt_succΩ₁' _)
    let γseq : ℕ → Ω₁.{u} := Nat.rec α₀ fun _ cur ↦ step cur
    have hγ_strict : StrictMono γseq := strictMono_nat_of_lt_succ fun k ↦ hstep_gt (γseq k)
    obtain ⟨ub, hub⟩ := exists_gt_of_countable_regular Cardinal.isRegular_aleph_one
      Cardinal.aleph0_lt_aleph_one (Set.countable_range γseq)
    have hbd : ∃ b : Ω₁.{u}, ∀ a ∈ Set.range γseq, a ≤ b := ⟨ub, fun a ha ↦ (hub a ha).le⟩
    let δ : Ω₁.{u} := lubOfBounded' hbd
    have hδlub : IsLUB (Set.range γseq) δ := isLUB_lubOfBounded' hbd
    have hδlim : Order.IsLimitElement δ := isLimitElement_of_isLUB_strictMono hγ_strict hδlub
    refine ⟨δ, le_antisymm ((hc₁ δ hδlim).2 ?_) ((hc₂ δ hδlim).2 ?_), hδlub.1 ⟨0, rfl⟩⟩
    · rintro _ ⟨α, hαδ, rfl⟩
      have hnot : ¬ ∀ y ∈ Set.range γseq, y ≤ α := fun hb ↦ hαδ.not_ge (hδlub.2 hb)
      push Not at hnot
      obtain ⟨_, ⟨k, rfl⟩, hαk⟩ := hnot
      have hto2_le : to₂ (γseq k) ≤ γseq (k + 1) :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans (lt_succΩ₁' _).le
      exact (hm₁ hαk.le).trans ((hto₂_spec (γseq k)).le.trans
        (hm₂ (hto2_le.trans (hδlub.1 ⟨k + 1, rfl⟩))))
    · rintro _ ⟨α, hαδ, rfl⟩
      have hnot : ¬ ∀ y ∈ Set.range γseq, y ≤ α := fun hb ↦ hαδ.not_ge (hδlub.2 hb)
      push Not at hnot
      obtain ⟨_, ⟨k, rfl⟩, hαk⟩ := hnot
      have hto1_le : to₁ (γseq k) ≤ γseq (k + 1) :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans (lt_succΩ₁' _).le
      exact (hm₂ hαk.le).trans ((hto₁_spec (γseq k)).le.trans
        (hm₁ (hto1_le.trans (hδlub.1 ⟨k + 1, rfl⟩))))

private lemma eq_of_Iio_eq {α : Type u} [LinearOrder α] {a b : α}
    (h : Set.Iio a = Set.Iio b) : a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have ha : a ∈ Set.Iio a := h ▸ hab
    exact False.elim (lt_irrefl a ha)
  · rfl
  · have hb : b ∈ Set.Iio b := h.symm ▸ hba
    exact False.elim (lt_irrefl b hb)

/-- **Foreman–Magidor–Shelah / Veličković Regular Cardinal Power Theorem under `MM`**:
in ZFC (formalized under standard Lean axioms), `Forcing.MartinsMaximum` implies
$\lambda^{\aleph_0} = \lambda$ for every regular
cardinal $\lambda \ge \aleph_2$. -/
theorem MartinsMaximum.pow_aleph0_eq_self_of_isRegular_of_mm (hmm : MartinsMaximum.{u})
    {lam : Cardinal.{u}} (hreg : lam.IsRegular) (h2 : Cardinal.aleph 2 ≤ lam) :
    lam ^ (ℵ₀ : Cardinal.{u}) = lam := by
  classical
  have hgt : ℵ₀ < lam := aleph0_lt_of_aleph_two_le h2
  have h1lt : (Cardinal.aleph 1 : Cardinal.{u}) < lam := aleph_one_lt_of_aleph_two_le h2
  have hlam_ne : lam ≠ 0 := hreg.pos.ne'
  refine le_antisymm ?_ (by
    simpa only [Cardinal.power_one] using
      Cardinal.power_le_power_left hlam_ne (one_lt_aleph0.le : (1 : Cardinal.{u}) ≤ ℵ₀))
  obtain ⟨S_nat, hS_stat, hS_disj, hS_cov⟩ := exists_partition_aleph_one_stationary_nat.{u}
  obtain ⟨E_lam, hE_sub, hE_stat, hE_disj⟩ :=
    exists_pairwise_disjoint_stationary_cofinalOmegaSet hreg hgt
  let Λ := lam.ord.ToType
  let canonSeq (β : Λ) : Ω₁.{u} → Λ :=
    if h : HasOmegaOneCofSeq β then h.choose else fun _ ↦ zeroToType' hreg
  have hcanon_spec : ∀ β (h : HasOmegaOneCofSeq β),
      Monotone (canonSeq β) ∧ (∀ α, canonSeq β α < β) ∧ IsLUB (Set.range (canonSeq β)) β ∧
      ∀ δ, Order.IsLimitElement δ → IsLUB (canonSeq β '' Set.Iio δ) (canonSeq β δ) := fun β h ↦ by
    dsimp only [canonSeq]
    simp only [h, ↓reduceDIte]
    exact h.choose_spec
  let IsNonConst (f : ℕ → Λ) : Prop := ∃ n₁ n₂ : ℕ, f n₁ ≠ f n₂
  have hcode_ex : ∀ f : ℕ → Λ, IsNonConst f → ∃ β : Λ,
      ∀ (n : ℕ) (ξ : Λ), f n = ξ ↔ IsStationary {α ∈ S_nat n | canonSeq β α ∈ E_lam ξ} := by
    intro f ⟨n₁, n₂, hne12⟩
    have hPS := isProjectiveStationary_codingSet hreg h2 hS_cov hE_sub hE_stat f
    obtain ⟨x, hx_mono, hx_cont, hx_mem, hx_cov⟩ :=
      strongReflectionPrinciple_of_martinsMaximum hmm (omegaOneEmb h2).injective hPS
    have hD₁ : IsClub {α : Ω₁.{u} | omegaOneEmb h2 ⁻¹' (x α : Set Λ) = Set.Iio α} :=
      isClub_preimage_eq_Iio_of_continuous_chain (omegaOneEmb h2).injective hx_mono hx_cont hx_cov
    have hη_ex : ∀ α : Ω₁.{u}, ∃ η : Λ, IsLUB (x α : Set Λ) η := fun α ↦ by
      obtain ⟨_, _, _, _, η, _, hηlub⟩ := hx_mem α
      exact ⟨η, hηlub⟩
    choose η hη_lub using hη_ex
    have hη_in_E : ∀ α n, α ∈ S_nat n → omegaOneEmb h2 ⁻¹' (x α : Set Λ) = Set.Iio α →
        η α ∈ E_lam (f n) := fun α n hαSn hαD₁ ↦ by
      obtain ⟨δ, hδ_pre, m, hδSm, η', hη'E, hη'lub⟩ := hx_mem α
      have hδα : δ = α := eq_of_Iio_eq (hδ_pre.symm.trans hαD₁)
      have hmn : m = n := by
        by_contra hne
        exact Set.disjoint_left.mp (hS_disj hne) (hδα ▸ hδSm) hαSn
      have hηeq : η α = η' := (hη_lub α).unique hη'lub
      exact hηeq.symm ▸ (hmn ▸ hη'E)
    have hη_mono : Monotone η := fun α₁ α₂ h12 ↦
      (hη_lub α₁).2 fun z hz ↦ (hη_lub α₂).1 (hx_mono h12 hz)
    have hη_cont : ∀ δ : Ω₁.{u}, Order.IsLimitElement δ → IsLUB (η '' Set.Iio δ) (η δ) := by
      intro δ hδlim
      refine ⟨by rintro _ ⟨α, hαδ, rfl⟩; exact hη_mono hαδ.le,
        fun u hu ↦ (hη_lub δ).2 fun z hz ↦ ?_⟩
      obtain ⟨α, hαδ, hzα⟩ := (hx_cont δ hδlim z).mp hz
      exact ((hη_lub α).1 hzα).trans (hu ⟨α, hαδ, rfl⟩)
    have hη_mk : #(Set.range η) < lam :=
      Cardinal.mk_range_le.trans_lt ((Cardinal.mk_ord_toType _).symm ▸ h1lt)
    obtain ⟨ub, hub⟩ := exists_gt_of_mk_lt_regular hreg hη_mk
    have hbd : ∃ b : Λ, ∀ a ∈ Set.range η, a ≤ b := ⟨ub, fun a ha ↦ (hub a ha).le⟩
    let β : Λ := lubOfBounded' hbd
    have hβ_lub : IsLUB (Set.range η) β := isLUB_lubOfBounded' hbd
    have hη_lt_β : ∀ α : Ω₁.{u}, η α < β := fun α₀ ↦ by
      refine lt_of_le_of_ne (hβ_lub.1 ⟨α₀, rfl⟩) fun hEq ↦ ?_
      have hconst : ∀ α ≥ α₀, η α = β := fun α hα ↦
        le_antisymm (hβ_lub.1 ⟨α, rfl⟩) (hEq ▸ hη_mono hα)
      have hclub : IsClub ({α : Ω₁.{u} | omegaOneEmb h2 ⁻¹' (x α : Set Λ) = Set.Iio α} ∩
          Set.Ici α₀) :=
        hD₁.inter Order.cof_aleph_one_ord_toType_ne_aleph0
          ⟨DirSupClosed.Ici α₀, IsCofinal.Ici α₀⟩
      obtain ⟨α₁, hα₁S, hα₁D, hα₁ge⟩ := hS_stat n₁ hclub
      obtain ⟨α₂, hα₂S, hα₂D, hα₂ge⟩ := hS_stat n₂ hclub
      have h1 : β ∈ E_lam (f n₁) := hconst α₁ hα₁ge ▸ hη_in_E α₁ n₁ hα₁S hα₁D
      have h2' : β ∈ E_lam (f n₂) := hconst α₂ hα₂ge ▸ hη_in_E α₂ n₂ hα₂S hα₂D
      exact Set.disjoint_left.mp (hE_disj hne12) h1 h2'
    have hβ_has : HasOmegaOneCofSeq β := ⟨η, hη_mono, hη_lt_β, hβ_lub, hη_cont⟩
    have hcs := hcanon_spec β hβ_has
    have hD₂ : IsClub {α : Ω₁.{u} | η α = canonSeq β α} :=
      isClub_eq_of_hasOmegaOneCofSeq hη_mono hη_lt_β hβ_lub hη_cont
        hcs.1 hcs.2.1 hcs.2.2.1 hcs.2.2.2
    have hD : IsClub ({α : Ω₁.{u} | omegaOneEmb h2 ⁻¹' (x α : Set Λ) = Set.Iio α} ∩
        {α : Ω₁.{u} | η α = canonSeq β α}) :=
      hD₁.inter Order.cof_aleph_one_ord_toType_ne_aleph0 hD₂
    refine ⟨β, fun n ξ ↦ ⟨fun hfn ↦ ?_, fun hst ↦ ?_⟩⟩
    · intro C hC
      obtain ⟨α, hαSn, ⟨hαD₁, hαD₂⟩, hαC⟩ :=
        hS_stat n (hD.inter Order.cof_aleph_one_ord_toType_ne_aleph0 hC)
      refine ⟨α, ⟨hαSn, ?_⟩, hαC⟩
      rw [← hαD₂, ← hfn]
      exact hη_in_E α n hαSn hαD₁
    · obtain ⟨α, ⟨hαSn, hαEξ⟩, hαD₁, hαD₂⟩ := hst hD
      have hαEfn : canonSeq β α ∈ E_lam (f n) := hαD₂ ▸ hη_in_E α n hαSn hαD₁
      by_contra hne
      exact Set.disjoint_left.mp (hE_disj hne) hαEfn hαEξ
  let Φ : (ℕ → Λ) → Λ ⊕ Λ := fun f ↦
    if h : IsNonConst f then Sum.inl (hcode_ex f h).choose else Sum.inr (f 0)
  have hΦ_inj : Function.Injective Φ := by
    intro f₁ f₂ hEq
    dsimp only [Φ] at hEq
    by_cases h₁ : IsNonConst f₁ <;> by_cases h₂ : IsNonConst f₂
    · simp only [h₁, h₂, ↓reduceDIte] at hEq
      have hβ : (hcode_ex f₁ h₁).choose = (hcode_ex f₂ h₂).choose := Sum.inl.inj hEq
      funext n
      have h1 := ((hcode_ex f₁ h₁).choose_spec n (f₁ n)).mp rfl
      rw [hβ] at h1
      exact (((hcode_ex f₂ h₂).choose_spec n (f₁ n)).mpr h1).symm
    · simp only [h₁, h₂, ↓reduceDIte, reduceCtorEq] at hEq
    · simp only [h₁, h₂, ↓reduceDIte, reduceCtorEq] at hEq
    · simp only [h₁, h₂, ↓reduceDIte] at hEq
      have h0 : f₁ 0 = f₂ 0 := Sum.inr.inj hEq
      have hc₁ : ∀ n, f₁ n = f₁ 0 := fun n ↦ by
        by_contra hne; exact h₁ ⟨n, 0, hne⟩
      have hc₂ : ∀ n, f₂ n = f₂ 0 := fun n ↦ by
        by_contra hne; exact h₂ ⟨n, 0, hne⟩
      funext n
      rw [hc₁ n, hc₂ n, h0]
  have hpow_eq : lam ^ (ℵ₀ : Cardinal.{u}) = #(ℕ → Λ) := by
    have hULift : #(ULift.{u} ℕ) = (ℵ₀ : Cardinal.{u}) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    have heq_fn : (ULift.{u} ℕ → Λ) ≃ (ℕ → Λ) := Equiv.arrowCongr Equiv.ulift (Equiv.refl Λ)
    rw [← Cardinal.mk_ord_toType lam, ← hULift, Cardinal.power_def, Cardinal.mk_congr heq_fn]
  calc lam ^ (ℵ₀ : Cardinal.{u}) = #(ℕ → Λ) := hpow_eq
    _ ≤ #(Λ ⊕ Λ) := Cardinal.mk_le_of_injective hΦ_inj
    _ = #Λ + #Λ := by rw [Cardinal.mk_sum, Cardinal.lift_id]
    _ = lam + lam := by rw [Cardinal.mk_ord_toType]
    _ = lam := Cardinal.add_eq_self hreg.aleph0_le

end RegularPowerCoding

end Forcing
