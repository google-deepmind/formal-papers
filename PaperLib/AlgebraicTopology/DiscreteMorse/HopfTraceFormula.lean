module

public import PaperLib.AlgebraicTopology.DiscreteMorse.HopfTrace
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Combinatorial Hopf Trace Formula on Simplicial Complexes

This module completes the discrete Morse homology and combinatorial Hopf trace development:
- `PreAbstractSimplicialComplex.FormanVectorField.finite_pairs`:
  finiteness of the set of pairs of any discrete vector field on a finite simplicial complex.
- `PreAbstractSimplicialComplex.FormanVectorField.cycle_eq_sum_criticalChain`:
  any `q`-cycle supported on critical and down-paired simplices equals the corresponding linear
  combination of critical chains $\overrightarrow{\sigma}^{(V)}$.
- `PreAbstractSimplicialComplex.FormanVectorField.boundary_criticalChain_eq_sum` and
  `PreAbstractSimplicialComplex.FormanVectorField.boundary_criticalChain`:
  explicit trajectory-sum formula for $\partial_q(\overrightarrow{\tau}^{(V)})$.
- `PreAbstractSimplicialComplex.FormanVectorField.morseBasis_repr_critical`:
  the critical-vs-co-critical inner product duality
  $\langle \xi, \overrightarrow{\sigma}^{(V)} \rangle_{\widetilde{S}_q^{(V)}} =
  \langle \overleftarrow{\sigma}^{(V)}, \xi \rangle_{S_q}$.
- `PreAbstractSimplicialComplex.FormanVectorField.chainMap_downPaired_diag_eq`:
  cancellation between down-paired and up-paired diagonal trace entries for any chain map.
- `PreAbstractSimplicialComplex.FormanVectorField.combinatorial_hopf_trace_formula` and
  `PreAbstractSimplicialComplex.FormanVectorField.combinatorial_hopf_trace_formula_hom`:
  the combinatorial Hopf trace formula for any chain map $\phi_\#$ on $C_\#(K; R)$ over any
  commutative ring `R`.

## References

* Sajal Mukherjee, Pritam Chandra Pramanik, *Combinatorial degree version of a generalized
  $\mathbb{Z}_p$-Tucker's lemma with a combinatorial proof*, arXiv:2511.10319 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset

namespace PreAbstractSimplicialComplex.FormanVectorField

open _root_.AbstractSimplicialComplex

section FinitePairs

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι}

/-- Any discrete vector field on a simplicial complex with finitely many faces has finitely many
matched pairs (including a possible `(∅, {v})` pair). -/
theorem finite_pairs (V : K.FormanVectorField) (hfin : K.faces.Finite) : V.pairs.Finite := by
  have hsub : V.pairs ⊆ insert (∅ : Finset ι) K.faces ×ˢ K.faces := fun p hp =>
    ⟨(V.lower_mem_or_empty hp).elim (fun h0 => h0 ▸ Set.mem_insert _ _)
      (fun hm => Set.mem_insert_of_mem _ hm), V.upper_mem hp⟩
  exact ((hfin.insert ∅).prod hfin).subset hsub

end FinitePairs

section SdiffSingleton

variable {ι : Type*} {K : _root_.AbstractSimplicialComplex ι}

private theorem sdiffSingleton_empty_isCritical_iff
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField) {β : Finset ι}
    (hpair : (∅, β) ∈ V.pairs) (σ : Finset ι) :
    (V.sdiffSingleton ∅ β).IsCritical σ ↔ V.IsCritical σ := by
  constructor
  · rintro ⟨hσK, hnone | hempty⟩
    · refine ⟨hσK, ?_⟩
      by_cases hσβ : σ = β
      · subst hσβ; exact Or.inr hpair
      · refine Or.inl fun a b hab => ?_
        by_cases heq : (a, b) = (∅, β)
        · cases heq; exact ⟨fun h0 => (K.isRelLowerSet_faces hσK).1.ne_empty h0, hσβ⟩
        · exact hnone a b ⟨hab, heq⟩
    · exact ⟨hσK, Or.inr hempty.1⟩
  · rintro ⟨hσK, hnone | hempty⟩
    · exact ⟨hσK, Or.inl fun a b hab => hnone a b hab.1⟩
    · by_cases hσβ : σ = β
      · subst hσβ; refine ⟨hσK, Or.inl fun a b hab => ?_⟩
        have hdis := V.disjoint_pairs hab.1 hpair hab.2; exact ⟨hdis.2.1.symm, hdis.2.2.2.symm⟩
      · exact ⟨hσK, Or.inr ⟨hempty, fun h => hσβ (congrArg Prod.snd h)⟩⟩

private theorem sdiffSingleton_empty_mem_downSet_iff
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField) (β σ : Finset ι) :
    σ ∈ (V.sdiffSingleton ∅ β).downSet ↔ σ ∈ V.downSet := by
  simp only [mem_downSet, isDownPaired_def, mem_sdiffSingleton_pairs]
  exact ⟨fun ⟨hσ, a, hne, hab, _⟩ => ⟨hσ, a, hne, hab⟩,
    fun ⟨hσ, a, hne, hab⟩ => ⟨hσ, a, hne, hab, fun h => hne.ne_empty (congrArg Prod.fst h)⟩⟩

private theorem sdiffSingleton_isCritical_of_disjoint
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField) (α β : Finset ι) {τ : Finset ι}
    (hτ : τ ∈ K) (hτα : τ ≠ α) (hτβ : τ ≠ β) :
    (V.sdiffSingleton α β).IsCritical τ ↔ V.IsCritical τ := by
  constructor
  · rintro ⟨_, hnone | hempty⟩
    · refine ⟨hτ, Or.inl fun a b hab => ?_⟩
      by_cases heq : (a, b) = (α, β)
      · cases heq; exact ⟨hτα, hτβ⟩
      · exact hnone a b ⟨hab, heq⟩
    · exact ⟨hτ, Or.inr hempty.1⟩
  · rintro ⟨_, hnone | hempty⟩
    · exact ⟨hτ, Or.inl fun a b hab => hnone a b hab.1⟩
    · exact ⟨hτ, Or.inr ⟨hempty, fun heq => hτβ (congrArg Prod.snd heq)⟩⟩

private theorem sdiffSingleton_isCritical_left
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField) {α β : Finset ι}
    (hpair : (α, β) ∈ V.pairs) (hα : α ∈ K) : (V.sdiffSingleton α β).IsCritical α :=
  ⟨hα, Or.inl fun _ _ hab =>
    have hdis := V.disjoint_pairs hab.1 hpair hab.2; ⟨hdis.1.symm, hdis.2.2.1.symm⟩⟩

private theorem sdiffSingleton_isCritical_right
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField) {α β : Finset ι}
    (hpair : (α, β) ∈ V.pairs) (hβ : β ∈ K) : (V.sdiffSingleton α β).IsCritical β :=
  ⟨hβ, Or.inl fun _ _ hab =>
    have hdis := V.disjoint_pairs hab.1 hpair hab.2; ⟨hdis.2.1.symm, hdis.2.2.2.symm⟩⟩

private theorem sdiffSingleton_mem_downSet_iff_of_ne
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField) {α β τ : Finset ι}
    (hτβ : τ ≠ β) : τ ∈ (V.sdiffSingleton α β).downSet ↔ τ ∈ V.downSet := by
  simp only [mem_downSet, isDownPaired_def, mem_sdiffSingleton_pairs]
  exact ⟨fun ⟨hτ, a, hne, hab, _⟩ => ⟨hτ, a, hne, hab⟩,
    fun ⟨hτ, a, hne, hab⟩ => ⟨hτ, a, hne, hab, fun h => hτβ (congrArg Prod.snd h)⟩⟩

private theorem sdiffSingleton_isCritical_of_isCritical
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField) {α β τ : Finset ι}
    (hαne : α.Nonempty) (hτ : V.IsCritical τ) : (V.sdiffSingleton α β).IsCritical τ :=
  ⟨hτ.1, hτ.2.elim (fun h => Or.inl fun a b hab => h a b hab.1)
    (fun h => Or.inr ⟨h, fun heq => hαne.ne_empty (congrArg Prod.fst heq).symm⟩)⟩

end SdiffSingleton

section CycleReduction

variable {ι : Type*} [LinearOrder ι] {K : _root_.AbstractSimplicialComplex ι}

private theorem vTrajectory_mapOfLe_weight
    {W V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hWV : W ≤ V) {q : ℕ} (P : W.VTrajectory q) (R : Type*) [Ring R] :
    (P.mapOfLe hWV).weight R = P.weight R := rfl

omit [LinearOrder ι] in
private theorem vTrajectory_mapOfLe_injective
    {W V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hWV : W ≤ V) {q : ℕ} : Function.Injective (VTrajectory.mapOfLe hWV (q := q)) := by
  intro P₁ P₂ heq
  have hlen : P₁.len = P₂.len := @congrArg (V.VTrajectory q) _ _ _ VTrajectory.len heq
  refine VTrajectory.ext hlen fun i => ?_
  have hb := congrFun (@congrArg (V.VTrajectory q) (ℕ → Finset ι) _ _
    (fun P k => if hk : k < P.len + 1 then P.beta ⟨k, hk⟩ else ∅) heq) (i : ℕ)
  have h1 : (i : ℕ) < (P₁.mapOfLe hWV).len + 1 := i.isLt
  have h2 : (i : ℕ) < (P₂.mapOfLe hWV).len + 1 := hlen ▸ i.isLt
  split_ifs at hb; exact hb

private theorem criticalChain_eq_sum_fintype
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] (q : ℕ) (σ : Finset ι) [Fintype (V.VTrajectory q)] :
    V.criticalChain hgrad hfin R q σ =
      ∑ P : V.VTrajectory q with P.init = σ, P.weight R • Finsupp.single P.termCell 1 := by
  have : Finite (V.VTrajectory q) := hgrad.finite_vTrajectory hfin q
  have hdef : V.criticalChain hgrad hfin R q σ =
      @Finset.sum (V.VTrajectory q) _ _
        (@Finset.filter (V.VTrajectory q) (fun P => P.init = σ) inferInstance
          (@Finset.univ (V.VTrajectory q) (Fintype.ofFinite _)))
        (fun P => P.weight R • Finsupp.single P.termCell (1 : R)) := rfl
  rw [hdef]; refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem coCriticalChain_eq_sum_fintype
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] (q : ℕ) (σ : Finset ι) [Fintype (V.CoVTrajectory q)] :
    V.coCriticalChain hgrad hfin R q σ =
      ∑ Q : V.CoVTrajectory q with Q.init = σ, Q.weight R • Finsupp.single Q.termCell 1 := by
  have : Finite (V.CoVTrajectory q) := hgrad.finite_coVTrajectory hfin q
  have hdef : V.coCriticalChain hgrad hfin R q σ =
      @Finset.sum (V.CoVTrajectory q) _ _
        (@Finset.filter (V.CoVTrajectory q) (fun Q => Q.init = σ) inferInstance
          (@Finset.univ (V.CoVTrajectory q) (Fintype.ofFinite _)))
        (fun Q => Q.weight R • Finsupp.single Q.termCell (1 : R)) := rfl
  rw [hdef]; refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem boundary_criticalChain_apply
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] {q : ℕ} [Fintype (V.VTrajectory (q + 1))]
    (τ : Finset ι) (d : K.RealizationCell q) :
    TauCeti.OrderedSimplicialChain.boundary R q (V.criticalChain hgrad hfin R (q + 1) τ) d =
      ∑ P : V.VTrajectory (q + 1) with P.init = τ, P.weight R * K.incidence R P.term d.val.val := by
  rw [criticalChain_eq_sum_fintype, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [map_smul, smul_apply, smul_eq_mul, boundary_single_apply_incidence]; rfl

private theorem criticalChain_eq_single_of_pairs_empty
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] {q : ℕ} (hVempty : V.pairs = ∅) (c : K.RealizationCell q) :
    V.criticalChain hgrad hfin R q c.val.val = Finsupp.single c 1 := by
  have : Finite (V.VTrajectory q) := hgrad.finite_vTrajectory hfin q
  let _ := Fintype.ofFinite (V.VTrajectory q)
  rw [criticalChain_eq_sum_fintype]
  let P₀ : V.VTrajectory q := VTrajectory.refl V c.val.property c.property
  rw [Finset.sum_eq_single P₀]
  · rw [VTrajectory.weight_refl (P := P₀) rfl R, one_smul]
    exact congrArg (Finsupp.single · (1 : R)) (Subtype.ext (Subtype.ext rfl))
  · intro P hP hne; rw [Finset.mem_filter] at hP
    have hlen0 : P.len = 0 := by
      by_contra hnz; have hp := P.paired ⟨0, Nat.pos_of_ne_zero hnz⟩; rw [hVempty] at hp; exact hp
    exact (hne (VTrajectory.ext hlen0 fun i => by
      rw [show i = 0 from Fin.ext (by have := i.isLt; omega)]; exact hP.2)).elim
  · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ P₀, rfl⟩)).elim

private theorem criticalChain_sdiffSingleton_of_forall_ne
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] {q : ℕ} {α β σ : Finset ι}
    (h : ∀ P : V.VTrajectory q, P.init = σ → ∀ i : Fin P.len, (P.alpha i, P.beta i.succ) ≠ (α, β)) :
    (V.sdiffSingleton α β).criticalChain (hgrad.sdiffSingleton α β) hfin R q σ =
      V.criticalChain hgrad hfin R q σ := by
  let W := V.sdiffSingleton α β
  have hgradW : W.IsGradient := hgrad.sdiffSingleton α β
  have : Finite (W.VTrajectory q) := hgradW.finite_vTrajectory hfin q
  have : Finite (V.VTrajectory q) := hgrad.finite_vTrajectory hfin q
  let _ := Fintype.ofFinite (W.VTrajectory q)
  let _ := Fintype.ofFinite (V.VTrajectory q)
  rw [criticalChain_eq_sum_fintype, criticalChain_eq_sum_fintype]
  refine Finset.sum_bij (fun P _ => P.mapOfLe (V.sdiffSingleton_le α β)) ?_ ?_ ?_ ?_
  · intro P hP
    rw [Finset.mem_filter] at hP ⊢
    exact ⟨Finset.mem_univ _, hP.2⟩
  · intro P₁ _ P₂ _ heq
    exact vTrajectory_mapOfLe_injective (V.sdiffSingleton_le α β) heq
  · intro P hP
    rw [Finset.mem_filter] at hP
    refine ⟨{ len := P.len, beta := P.beta, alpha := P.alpha
              beta_mem := P.beta_mem, alpha_mem := P.alpha_mem
              paired := fun i => ⟨P.paired i, h P hP.2 i⟩
              facet := P.facet, ne_step := P.ne_step },
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP.2⟩, VTrajectory.ext rfl fun _ => rfl⟩
  · intro P _; rfl

private theorem criticalChain_sdiffSingleton_empty
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] (q : ℕ) (β σ : Finset ι) :
    (V.sdiffSingleton ∅ β).criticalChain (hgrad.sdiffSingleton ∅ β) hfin R q σ =
      V.criticalChain hgrad hfin R q σ :=
  criticalChain_sdiffSingleton_of_forall_ne hgrad hfin R fun P _ i heq =>
    (K.isRelLowerSet_faces (P.alpha_mem i).1).1.ne_empty (congrArg Prod.fst heq)

private theorem criticalChain_sdiffSingleton_of_beta_card_ne
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [Ring R] {q : ℕ} {α β : Finset ι} (hcard : β.card ≠ q + 1) (σ : Finset ι) :
    (V.sdiffSingleton α β).criticalChain (hgrad.sdiffSingleton α β) hfin R q σ =
      V.criticalChain hgrad hfin R q σ :=
  criticalChain_sdiffSingleton_of_forall_ne hgrad hfin R fun P _ i heq => by
    have hbc := (P.beta_mem i.succ).2
    rw [(Prod.mk.inj (Set.mem_singleton_iff.mp heq)).2] at hbc
    exact hcard hbc

private theorem vTrajectory_snoc_weight_local
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {q : ℕ} (P : V.VTrajectory (q + 1)) {α η : Finset ι}
    (hα : α ∈ K) (hαcard : α.card = q + 1) (hpair : (α, η) ∈ V.pairs)
    (hfac : α ⊂ P.term) (hne : P.term ≠ η) (R : Type*) [Ring R] :
    (P.snoc hα hαcard hpair hfac hne).weight R =
      P.weight R * (- K.incidence R P.term α * K.incidence R η α) := by
  change (VTrajectory.trans P
    (VTrajectory.single (P.beta_mem _).1 (P.beta_mem _).2 hα hαcard hpair hfac hne) rfl).weight R =
    _
  rw [VTrajectory.weight_trans P _ rfl]; congr 1
  have hprod : (∏ i : Fin 1,
      (-K.incidence ℤ (if (i.castSucc : ℕ) = 0 then P.term else η) α *
        K.incidence ℤ (if (i.succ : ℕ) = 0 then P.term else η) α)) =
      -K.incidence ℤ P.term α * K.incidence ℤ η α := by
    rw [Fintype.prod_unique]; simp [Fin.castSucc_zero, Fin.succ_zero_eq_one]
  change ((∏ i : Fin 1,
      (-K.incidence ℤ (if (i.castSucc : ℕ) = 0 then P.beta (Fin.last P.len) else η) α *
        K.incidence ℤ (if (i.succ : ℕ) = 0 then P.beta (Fin.last P.len) else η) α) : ℤ) : R) =
    _
  rw [← VTrajectory.term_def P, hprod, Int.cast_mul, Int.cast_neg, K.incidence_int_cast R,
    K.incidence_int_cast R]

omit [LinearOrder ι] in
private theorem vTrajectory_snoc_trans_step
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (P₁ : V.VTrajectory (q + 1)) (P₂ : V.VTrajectory (q + 1))
    {α β : Finset ι} (hα : α ∈ K) (hαcard : α.card = q + 1) (hpair : (α, β) ∈ V.pairs)
    (hfac : α ⊂ P₁.term) (hne : P₁.term ≠ β) (h2 : β = P₂.init) :
    let P' := (P₁.snoc hα hαcard hpair hfac hne).trans P₂ (by rw [VTrajectory.snoc_term, h2])
    let idx : Fin P'.len := ⟨P₁.len, by change P₁.len < P₁.len + 1 + P₂.len; omega⟩
    P'.alpha idx = α ∧ P'.beta idx.succ = β := by
  intro P' idx; constructor
  · let j : Fin (P₁.snoc hα hαcard hpair hfac hne).len :=
      ⟨P₁.len, by rw [VTrajectory.snoc_len]; omega⟩
    change Fin.addCases (P₁.snoc hα hαcard hpair hfac hne).alpha P₂.alpha (Fin.castAdd P₂.len j) = α
    rw [Fin.addCases_left]
    change Fin.addCases P₁.alpha (fun _ : Fin 1 => α) (Fin.natAdd P₁.len (0 : Fin 1)) = α
    rw [Fin.addCases_right]
  · change (if _ : P₁.len + 1 ≤ P₁.len + 1 then
      (P₁.snoc hα hαcard hpair hfac hne).beta ⟨P₁.len + 1, Nat.lt_succ_self _⟩
      else P₂.beta ⟨(P₁.len + 1) - (P₁.len + 1), by omega⟩) = β
    rw [dite_eq_left (le_refl _)]; exact VTrajectory.snoc_term P₁ hα hαcard hpair hfac hne

private abbrev HitDom (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (k' : ℕ) (α β σ : Finset ι) :=
  {P : V.VTrajectory (k' + 1) //
    P.init = σ ∧ ∃ i : Fin P.len, (P.alpha i, P.beta i.succ) = (α, β)}

private abbrev HitCod (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (k' : ℕ) (α β σ : Finset ι) :=
  {P₁ : (V.sdiffSingleton α β).VTrajectory (k' + 1) // P₁.init = σ ∧ α ⊂ P₁.term} ×
    {P₂ : (V.sdiffSingleton α β).VTrajectory (k' + 1) // P₂.init = β}

private def vTrajectoryHitToFun
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} (hgrad : V.IsGradient)
    {k' : ℕ} {α β σ : Finset ι} (hpair : (α, β) ∈ V.pairs)
    (P : HitDom V k' α β σ) : HitCod V k' α β σ :=
  let i : Fin P.val.len := P.property.2.choose
  have hi := P.property.2.choose_spec
  have hiβ : P.val.beta i.succ = β := congrArg Prod.snd hi
  let P₁ : (V.sdiffSingleton α β).VTrajectory (k' + 1) :=
    { len := i
      beta := fun k => P.val.beta ⟨k, by have := k.isLt; have := i.isLt; omega⟩
      alpha := fun k => P.val.alpha ⟨k, by have := k.isLt; have := i.isLt; omega⟩
      beta_mem := fun _ => P.val.beta_mem _
      alpha_mem := fun _ => P.val.alpha_mem _
      paired := fun k => by
        have hlt : (k : ℕ) < P.val.len := lt_trans k.isLt i.isLt
        refine ⟨?_, fun heq => ?_⟩
        · rw [show (⟨(k.succ : ℕ), by have := k.succ.isLt; have := i.isLt; omega⟩ :
              Fin (P.val.len + 1)) = (⟨k, hlt⟩ : Fin P.val.len).succ from
            Fin.ext (by simp only [Fin.val_succ])]
          exact P.val.paired ⟨k, hlt⟩
        · have hval := congrArg Fin.val (hgrad.beta_injective P.val
            ((congrArg Prod.snd heq).trans hiβ.symm))
          simp only [Fin.val_succ] at hval; have := k.isLt; omega
      facet := fun k => P.val.facet ⟨k, lt_trans k.isLt i.isLt⟩
      ne_step := fun k => P.val.ne_step ⟨k, lt_trans k.isLt i.isLt⟩ }
  have hP₁_fac : α ⊂ P₁.term := by
    have ht : P₁.term = P.val.beta i.castSucc := congrArg P.val.beta (Fin.ext (by simp [P₁]))
    have hiα : P.val.alpha i = α := congrArg Prod.fst hi
    have hf := P.val.facet i; rw [hiα] at hf; rwa [ht]
  let P₂ := P.val.drop (i + 1) i.isLt
  have hP₂_init : P₂.init = β := by
    rw [VTrajectory.drop_init]
    exact (congrArg P.val.beta (Fin.ext (by simp [Fin.val_succ]))).trans hiβ
  (⟨P₁, (congrArg P.val.beta (Fin.ext rfl)).trans P.property.1, hP₁_fac⟩,
    ⟨hgrad.liftSdiffSingletonOfInit hpair P₂ hP₂_init, hP₂_init⟩)

omit [LinearOrder ι] in
private theorem vTrajectoryHitInvFun_ne
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {k' : ℕ} {α β σ : Finset ι} (hpair : (α, β) ∈ V.pairs) (hα : α ∈ K) (hσ : V.IsCritical σ)
    (P₁ : (V.sdiffSingleton α β).VTrajectory (k' + 1)) (h1 : P₁.init = σ) : P₁.term ≠ β := by
  intro heq
  by_cases hlen : P₁.len = 0
  · exact V.not_isDownPaired_of_isCritical
      ((h1.symm.trans ((VTrajectory.init_eq_term_of_len_zero hlen).trans heq)) ▸ hσ)
      ⟨V.upper_mem hpair, α, (K.isRelLowerSet_faces hα).1, hpair⟩
  · have hdown := VTrajectory.term_mem_downSet_of_pos (Nat.pos_of_ne_zero hlen)
    rw [heq] at hdown
    exact (V.sdiffSingleton α β).not_isDownPaired_of_isCritical
      (sdiffSingleton_isCritical_right V hpair (V.upper_mem hpair)) hdown

private def vTrajectoryHitInvFun
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {k' : ℕ} {α β σ : Finset ι} (hpair : (α, β) ∈ V.pairs) (hα : α ∈ K)
    (hαcard : α.card = k' + 1) (hσ : V.IsCritical σ) (x : HitCod V k' α β σ) :
    HitDom V k' α β σ :=
  let P₁ := x.1.val
  let P₂ := x.2.val
  have hfac : α ⊂ (P₁.mapOfLe (V.sdiffSingleton_le α β)).term := x.1.property.2
  have hne : (P₁.mapOfLe (V.sdiffSingleton_le α β)).term ≠ β :=
    vTrajectoryHitInvFun_ne hpair hα hσ P₁ x.1.property.1
  let P' := ((P₁.mapOfLe (V.sdiffSingleton_le α β)).snoc hα hαcard hpair hfac hne).trans
    (P₂.mapOfLe (V.sdiffSingleton_le α β))
    (by rw [VTrajectory.snoc_term, VTrajectory.mapOfLe_init, x.2.property])
  have hstep := vTrajectory_snoc_trans_step (P₁.mapOfLe (V.sdiffSingleton_le α β))
    (P₂.mapOfLe (V.sdiffSingleton_le α β)) hα hαcard hpair hfac hne x.2.property.symm
  have hinit' : P'.init = σ := by
    rw [VTrajectory.trans_init, VTrajectory.snoc_init, VTrajectory.mapOfLe_init]
    exact x.1.property.1
  have hlen' : P₁.len < P'.len := by
    change P₁.len < ((P₁.mapOfLe (V.sdiffSingleton_le α β)).snoc _ _ _ _ _).len + P₂.len
    rw [VTrajectory.snoc_len, VTrajectory.mapOfLe_len]; omega
  ⟨P', hinit', ⟨⟨P₁.len, hlen'⟩, Prod.ext hstep.1 hstep.2⟩⟩

omit [LinearOrder ι] in
private theorem vTrajectoryHitInvFun_len
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {k' : ℕ} {α β σ : Finset ι} (hpair : (α, β) ∈ V.pairs) (hα : α ∈ K)
    (hαcard : α.card = k' + 1) (hσ : V.IsCritical σ) (x : HitCod V k' α β σ) :
    (vTrajectoryHitInvFun hpair hα hαcard hσ x).val.len = x.1.val.len + 1 + x.2.val.len := rfl

omit [LinearOrder ι] in
private theorem vTrajectoryHitInvFun_step
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {k' : ℕ} {α β σ : Finset ι} (hpair : (α, β) ∈ V.pairs) (hα : α ∈ K)
    (hαcard : α.card = k' + 1) (hσ : V.IsCritical σ) (x : HitCod V k' α β σ) :
    let P := (vTrajectoryHitInvFun hpair hα hαcard hσ x).val
    let idx : Fin P.len := ⟨x.1.val.len, by rw [vTrajectoryHitInvFun_len]; omega⟩
    P.alpha idx = α ∧ P.beta idx.succ = β :=
  vTrajectory_snoc_trans_step (x.1.val.mapOfLe (V.sdiffSingleton_le α β))
    (x.2.val.mapOfLe (V.sdiffSingleton_le α β)) hα hαcard hpair x.1.property.2 _ x.2.property.symm

omit [LinearOrder ι] in
private theorem vTrajectoryHitInvFun_beta_le
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {k' : ℕ} {α β σ : Finset ι} (hpair : (α, β) ∈ V.pairs) (hα : α ∈ K)
    (hαcard : α.card = k' + 1) (hσ : V.IsCritical σ) (x : HitCod V k' α β σ)
    {k : ℕ} (hk : k ≤ x.1.val.len)
    (hlt : k < (vTrajectoryHitInvFun hpair hα hαcard hσ x).val.len + 1) :
    (vTrajectoryHitInvFun hpair hα hαcard hσ x).val.beta ⟨k, hlt⟩ =
      x.1.val.beta ⟨k, Nat.lt_succ_of_le hk⟩ := by
  change (if hle : k ≤ x.1.val.len + 1 then
      if hle1 : k ≤ x.1.val.len then x.1.val.beta ⟨k, Nat.lt_succ_of_le hle1⟩
      else if _ : k - x.1.val.len = 0 then x.1.val.term else β
    else x.2.val.beta ⟨k - (x.1.val.len + 1), by rw [vTrajectoryHitInvFun_len] at hlt; omega⟩) = _
  rw [dite_eq_left (Nat.le_succ_of_le hk), dite_eq_left hk]

omit [LinearOrder ι] in
private theorem vTrajectoryHitInvFun_beta_ge
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {k' : ℕ} {α β σ : Finset ι} (hpair : (α, β) ∈ V.pairs) (hα : α ∈ K)
    (hαcard : α.card = k' + 1) (hσ : V.IsCritical σ) (x : HitCod V k' α β σ)
    {k : ℕ} (hk : k ≤ x.2.val.len)
    (hlt : x.1.val.len + 1 + k < (vTrajectoryHitInvFun hpair hα hαcard hσ x).val.len + 1) :
    (vTrajectoryHitInvFun hpair hα hαcard hσ x).val.beta ⟨x.1.val.len + 1 + k, hlt⟩ =
      x.2.val.beta ⟨k, Nat.lt_succ_of_le hk⟩ := by
  change (if hle : x.1.val.len + 1 + k ≤ x.1.val.len + 1 then
      if hle1 : x.1.val.len + 1 + k ≤ x.1.val.len then x.1.val.beta ⟨x.1.val.len + 1 + k, by omega⟩
      else if _ : (x.1.val.len + 1 + k) - x.1.val.len = 0 then x.1.val.term else β
    else x.2.val.beta ⟨(x.1.val.len + 1 + k) - (x.1.val.len + 1), by
      rw [vTrajectoryHitInvFun_len] at hlt; omega⟩) = _
  by_cases hk0 : k = 0
  · subst hk0
    rw [dite_eq_left (le_refl _), dite_eq_right (by omega), dite_eq_right (by omega)]
    exact x.2.property.symm
  · rw [dite_eq_right (by omega)]
    exact congrArg x.2.val.beta (Fin.ext (by simp))

private theorem vTrajectoryHitInvFun_weight_termCell
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    {k' : ℕ} {α β σ : Finset ι} (hpair : (α, β) ∈ V.pairs) (hα : α ∈ K)
    (hαcard : α.card = k' + 1) (hσ : V.IsCritical σ) (x : HitCod V k' α β σ)
    (R : Type*) [Ring R] :
    (vTrajectoryHitInvFun hpair hα hαcard hσ x).val.weight R =
      x.1.val.weight R * (- K.incidence R x.1.val.term α * K.incidence R β α) * x.2.val.weight R ∧
      (vTrajectoryHitInvFun hpair hα hαcard hσ x).val.termCell = x.2.val.termCell := by
  have hfac : α ⊂ (x.1.val.mapOfLe (V.sdiffSingleton_le α β)).term := x.1.property.2
  have hne : (x.1.val.mapOfLe (V.sdiffSingleton_le α β)).term ≠ β :=
    vTrajectoryHitInvFun_ne hpair hα hσ x.1.val x.1.property.1
  have hmatch : ((x.1.val.mapOfLe (V.sdiffSingleton_le α β)).snoc hα hαcard hpair hfac hne).term =
      (x.2.val.mapOfLe (V.sdiffSingleton_le α β)).init := by
    rw [VTrajectory.snoc_term, VTrajectory.mapOfLe_init, x.2.property]
  constructor
  · change (((x.1.val.mapOfLe (V.sdiffSingleton_le α β)).snoc hα hαcard hpair hfac hne).trans
      (x.2.val.mapOfLe (V.sdiffSingleton_le α β)) hmatch).weight R = _
    rw [VTrajectory.weight_trans, vTrajectory_snoc_weight_local, vTrajectory_mapOfLe_weight,
      vTrajectory_mapOfLe_weight]; rfl
  · refine Subtype.ext (Subtype.ext ?_)
    change (((x.1.val.mapOfLe (V.sdiffSingleton_le α β)).snoc hα hαcard hpair hfac hne).trans
      (x.2.val.mapOfLe (V.sdiffSingleton_le α β)) hmatch).term = x.2.val.term
    rw [VTrajectory.trans_term]; rfl

omit [LinearOrder ι] in
private theorem vTrajectoryHitLeftInv
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} (hgrad : V.IsGradient)
    {k' : ℕ} {α β σ : Finset ι} (hpair : (α, β) ∈ V.pairs) (hα : α ∈ K)
    (hαcard : α.card = k' + 1) (hσ : V.IsCritical σ) (P : HitDom V k' α β σ) :
    vTrajectoryHitInvFun hpair hα hαcard hσ (vTrajectoryHitToFun hgrad hpair P) = P := by
  let i : Fin P.val.len := P.property.2.choose
  have hiβ : P.val.beta i.succ = β := congrArg Prod.snd P.property.2.choose_spec
  let x := vTrajectoryHitToFun hgrad hpair P
  have hx1 : x.1.val.len = i := rfl; have hx2 : x.2.val.len = P.val.len - ((i : ℕ) + 1) := rfl
  have hlen : (vTrajectoryHitInvFun hpair hα hαcard hσ x).val.len = P.val.len := by
    rw [vTrajectoryHitInvFun_len, hx1, hx2]; have := i.isLt; omega
  refine Subtype.ext (VTrajectory.ext hlen fun k => ?_)
  have hk : (k : ℕ) < P.val.len + 1 := hlen ▸ k.isLt
  by_cases h1 : (k : ℕ) ≤ (i : ℕ)
  · change (vTrajectoryHitInvFun hpair hα hαcard hσ x).val.beta ⟨k, k.isLt⟩ =
      P.val.beta (Fin.cast _ k)
    rw [vTrajectoryHitInvFun_beta_le hpair hα hαcard hσ x (hx1 ▸ h1)]
    exact congrArg P.val.beta (Fin.ext rfl)
  · by_cases h2 : (k : ℕ) = (i : ℕ) + 1
    · have hkeq : (⟨x.1.val.len + 1 + 0, by rw [vTrajectoryHitInvFun_len, hx1, hx2]; omega⟩ :
          Fin ((vTrajectoryHitInvFun hpair hα hαcard hσ x).val.len + 1)) = k :=
        Fin.ext (by simp [hx1, h2])
      rw [← hkeq,
        (vTrajectoryHitInvFun_beta_ge hpair hα hαcard hσ x (Nat.zero_le _) _).trans x.2.property]
      exact hiβ.symm.trans (congrArg P.val.beta (Fin.ext (by simp [Fin.val_succ, hx1])))
    · let r := (k : ℕ) - ((i : ℕ) + 1)
      have hr : r ≤ x.2.val.len := by dsimp only [r]; rw [hx2]; omega
      have hkeq : (⟨x.1.val.len + 1 + r, by rw [vTrajectoryHitInvFun_len, hx1, hx2]; omega⟩ :
          Fin ((vTrajectoryHitInvFun hpair hα hαcard hσ x).val.len + 1)) = k :=
        Fin.ext (by simp [hx1, r]; omega)
      change (vTrajectoryHitInvFun hpair hα hαcard hσ x).val.beta k = P.val.beta (Fin.cast _ k)
      rw [← hkeq, vTrajectoryHitInvFun_beta_ge hpair hα hαcard hσ x hr]
      exact congrArg P.val.beta (Fin.ext rfl)

omit [LinearOrder ι] in
private theorem vTrajectoryHitRightInv
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} (hgrad : V.IsGradient)
    {k' : ℕ} {α β σ : Finset ι} (hpair : (α, β) ∈ V.pairs) (hα : α ∈ K)
    (hαcard : α.card = k' + 1) (hσ : V.IsCritical σ) (x : HitCod V k' α β σ) :
    vTrajectoryHitToFun hgrad hpair (vTrajectoryHitInvFun hpair hα hαcard hσ x) = x := by
  let Q := vTrajectoryHitInvFun hpair hα hαcard hσ x
  have hstep := vTrajectoryHitInvFun_step hpair hα hαcard hσ x
  let i' : Fin Q.val.len := Q.property.2.choose
  have hi'_val : (i' : ℕ) = x.1.val.len := by
    have hval := congrArg Fin.val (hgrad.beta_injective Q.val
      ((congrArg Prod.snd Q.property.2.choose_spec).trans hstep.2.symm))
    simp only [Fin.val_succ] at hval; omega
  refine Prod.ext (Subtype.ext (VTrajectory.ext hi'_val fun k => ?_))
    (Subtype.ext (VTrajectory.ext (by
      change Q.val.len - ((i' : ℕ) + 1) = x.2.val.len
      rw [hi'_val, vTrajectoryHitInvFun_len]; omega)
      fun k => ?_))
  · have hk : (k : ℕ) ≤ x.1.val.len := by
      have hkl := k.isLt; change (k : ℕ) < (i' : ℕ) + 1 at hkl; omega
    change Q.val.beta ⟨k, by have := i'.isLt; omega⟩ = x.1.val.beta (Fin.cast _ k)
    rw [vTrajectoryHitInvFun_beta_le hpair hα hαcard hσ x hk]
    exact congrArg x.1.val.beta (Fin.ext rfl)
  · have hk : (k : ℕ) ≤ x.2.val.len := by
      have hkl := k.isLt; change (k : ℕ) < Q.val.len - ((i' : ℕ) + 1) + 1 at hkl
      rw [hi'_val, vTrajectoryHitInvFun_len] at hkl; omega
    have hlt1 : (i' : ℕ) + 1 + (k : ℕ) < Q.val.len + 1 := by
      rw [hi'_val, vTrajectoryHitInvFun_len]; omega
    have hkeq : (⟨(i' : ℕ) + 1 + (k : ℕ), hlt1⟩ : Fin (Q.val.len + 1)) =
        ⟨x.1.val.len + 1 + (k : ℕ), by rw [vTrajectoryHitInvFun_len]; omega⟩ :=
      Fin.ext (by simp [hi'_val])
    change Q.val.beta ⟨(i' : ℕ) + 1 + (k : ℕ), hlt1⟩ = x.2.val.beta (Fin.cast _ k)
    rw [hkeq, vTrajectoryHitInvFun_beta_ge hpair hα hαcard hσ x hk]
    exact congrArg x.2.val.beta (Fin.ext rfl)

private def vTrajectoryHitEquiv
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} (hgrad : V.IsGradient)
    {k' : ℕ} {α β σ : Finset ι} (hpair : (α, β) ∈ V.pairs) (hα : α ∈ K)
    (hαcard : α.card = k' + 1) (hσ : V.IsCritical σ) :
    HitDom V k' α β σ ≃ HitCod V k' α β σ :=
  { toFun := vTrajectoryHitToFun hgrad hpair
    invFun := vTrajectoryHitInvFun hpair hα hαcard hσ
    left_inv := vTrajectoryHitLeftInv hgrad hpair hα hαcard hσ
    right_inv := vTrajectoryHitRightInv hgrad hpair hα hαcard hσ }

private theorem sum_subtype_filter {A M : Type*} [Fintype A] [AddCommMonoid M]
    (p : A → Prop) [DecidablePred p] (f : A → M) :
    (∑ x : {x : A // p x}, f x.val) = ∑ x : A with p x, f x := by
  classical
  rw [← Finset.sum_coe_sort (Finset.univ.filter p)]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun x => by simp) _ _ fun _ => rfl

private theorem criticalChain_split_sdiffSingleton
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite) (R : Type*) [CommRing R]
    {k' : ℕ} {α β σ : Finset ι} (hpair : (α, β) ∈ V.pairs) (hα : α ∈ K)
    (hαcard : α.card = k' + 1) (hσ : V.IsCritical σ) :
    V.criticalChain hgrad hfin R (k' + 1) σ =
      (V.sdiffSingleton α β).criticalChain (hgrad.sdiffSingleton α β) hfin R (k' + 1) σ +
        (- K.incidence R β α *
          TauCeti.OrderedSimplicialChain.boundary R k'
            ((V.sdiffSingleton α β).criticalChain (hgrad.sdiffSingleton α β) hfin R (k' + 1) σ)
            ⟨⟨α, hα⟩, hαcard⟩) •
          (V.sdiffSingleton α β).criticalChain (hgrad.sdiffSingleton α β) hfin R (k' + 1) β := by
  classical
  let W := V.sdiffSingleton α β
  have hgradW : W.IsGradient := hgrad.sdiffSingleton α β
  have : Finite (V.VTrajectory (k' + 1)) := hgrad.finite_vTrajectory hfin (k' + 1)
  have : Finite (W.VTrajectory (k' + 1)) := hgradW.finite_vTrajectory hfin (k' + 1)
  let _ := Fintype.ofFinite (V.VTrajectory (k' + 1))
  let _ := Fintype.ofFinite (W.VTrajectory (k' + 1))
  let e := vTrajectoryHitEquiv hgrad hpair hα hαcard hσ
  have havoid : (∑ P : V.VTrajectory (k' + 1) with
      P.init = σ ∧ ¬ ∃ i : Fin P.len, (P.alpha i, P.beta i.succ) = (α, β),
      P.weight R • Finsupp.single P.termCell 1) =
      W.criticalChain hgradW hfin R (k' + 1) σ := by
    rw [criticalChain_eq_sum_fintype]
    refine (Finset.sum_bij (fun P _ => P.mapOfLe (V.sdiffSingleton_le α β)) ?_ ?_ ?_ ?_).symm
    · intro P hP; rw [Finset.mem_filter] at hP ⊢
      exact ⟨Finset.mem_univ _, hP.2, fun ⟨i, hi⟩ => (P.paired i).2 hi⟩
    · intro _ _ _ _ heq; exact vTrajectory_mapOfLe_injective (V.sdiffSingleton_le α β) heq
    · intro P hP; rw [Finset.mem_filter] at hP; push Not at hP
      exact ⟨{ len := P.len, beta := P.beta, alpha := P.alpha
               beta_mem := P.beta_mem, alpha_mem := P.alpha_mem
               paired := fun i => ⟨P.paired i, hP.2.2 i⟩
               facet := P.facet, ne_step := P.ne_step },
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP.2.1⟩, VTrajectory.ext rfl fun _ => rfl⟩
    · intro _ _; rfl
  have hhit : (∑ P : V.VTrajectory (k' + 1) with
      P.init = σ ∧ ∃ i : Fin P.len, (P.alpha i, P.beta i.succ) = (α, β),
      P.weight R • Finsupp.single P.termCell 1) =
      (- K.incidence R β α *
        TauCeti.OrderedSimplicialChain.boundary R k'
          (W.criticalChain hgradW hfin R (k' + 1) σ) ⟨⟨α, hα⟩, hαcard⟩) •
        W.criticalChain hgradW hfin R (k' + 1) β := by
    rw [← sum_subtype_filter
      (fun P : V.VTrajectory (k' + 1) =>
        P.init = σ ∧ ∃ i : Fin P.len, (P.alpha i, P.beta i.succ) = (α, β))
      (fun P => P.weight R • Finsupp.single P.termCell (1 : R))]
    rw [Fintype.sum_equiv e _ (fun x =>
      ((x.1.val.weight R * (- K.incidence R x.1.val.term α * K.incidence R β α)) *
        x.2.val.weight R) • Finsupp.single x.2.val.termCell (1 : R))]
    · rw [Fintype.sum_prod_type]
      have hsmul : ∀ (a : {P₁ : W.VTrajectory (k' + 1) // P₁.init = σ ∧ α ⊂ P₁.term})
          (b : {P₂ : W.VTrajectory (k' + 1) // P₂.init = β}),
          ((a.val.weight R * (- K.incidence R a.val.term α * K.incidence R β α)) * b.val.weight R) •
            Finsupp.single b.val.termCell (1 : R) =
          (a.val.weight R * (- K.incidence R a.val.term α * K.incidence R β α)) •
            (b.val.weight R • Finsupp.single b.val.termCell (1 : R)) :=
        fun _ _ => (smul_smul _ _ _).symm
      simp_rw [hsmul, ← Finset.smul_sum, ← Finset.sum_smul]
      rw [sum_subtype_filter (fun P₂ : W.VTrajectory (k' + 1) => P₂.init = β)
        (fun P₂ => P₂.weight R • Finsupp.single P₂.termCell (1 : R)),
        ← criticalChain_eq_sum_fintype hgradW hfin]
      congr 1
      rw [sum_subtype_filter
        (fun P₁ : W.VTrajectory (k' + 1) => P₁.init = σ ∧ α ⊂ P₁.term)
        (fun P₁ => P₁.weight R * (- K.incidence R P₁.term α * K.incidence R β α)),
        boundary_criticalChain_apply]
      have hsub : (∑ P₁ : W.VTrajectory (k' + 1) with P₁.init = σ ∧ α ⊂ P₁.term,
          P₁.weight R * (- K.incidence R P₁.term α * K.incidence R β α)) =
          ∑ P₁ : W.VTrajectory (k' + 1) with P₁.init = σ,
          P₁.weight R * (- K.incidence R P₁.term α * K.incidence R β α) := by
        refine Finset.sum_subset (fun x hx => ?_) fun x hx hnot => ?_
        · rw [Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ _, hx.2.1⟩
        · rw [Finset.mem_filter] at hx hnot
          have hinc := K.incidence_eq_zero_of_not_ssubset R
            (fun h => hnot ⟨Finset.mem_univ _, hx.2, h⟩)
          rw [hinc, neg_zero, zero_mul, mul_zero]
      rw [hsub, Finset.mul_sum]; refine Finset.sum_congr rfl fun P₁ _ => by ring
    · intro P
      conv_lhs => rw [(e.symm_apply_apply P).symm]
      have hwt := vTrajectoryHitInvFun_weight_termCell hpair hα hαcard hσ (e P) R
      change (vTrajectoryHitInvFun hpair hα hαcard hσ (e P)).val.weight R •
          Finsupp.single (vTrajectoryHitInvFun hpair hα hαcard hσ (e P)).val.termCell (1 : R) = _
      rw [hwt.1, hwt.2]
  rw [criticalChain_eq_sum_fintype]
  have hpart := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun P : V.VTrajectory (k' + 1) => P.init = σ)
    (fun P : V.VTrajectory (k' + 1) => ∃ i : Fin P.len, (P.alpha i, P.beta i.succ) = (α, β))
    (fun P => P.weight R • Finsupp.single P.termCell (1 : R))).symm
  simp only [Finset.filter_filter] at hpart
  rw [hpart]; exact (add_comm _ _).trans (congrArg₂ (· + ·) havoid hhit)

private theorem boundary_criticalChain_beta_apply_alpha
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField} (hgrad : V.IsGradient)
    (hfin : K.toPreAbstractSimplicialComplex.faces.Finite) (R : Type*) [Ring R]
    {k' : ℕ} {α β : Finset ι} (hpair : (α, β) ∈ V.pairs) (hα : α ∈ K) (hβ : β ∈ K)
    (hαcard : α.card = k' + 1) (hβcard : β.card = (k' + 1) + 1) :
    TauCeti.OrderedSimplicialChain.boundary R k'
      ((V.sdiffSingleton α β).criticalChain (hgrad.sdiffSingleton α β) hfin R (k' + 1) β)
      ⟨⟨α, hα⟩, hαcard⟩ = K.incidence R β α := by
  let W := V.sdiffSingleton α β
  have hgradW : W.IsGradient := hgrad.sdiffSingleton α β
  have : Finite (W.VTrajectory (k' + 1)) := hgradW.finite_vTrajectory hfin (k' + 1)
  let _ := Fintype.ofFinite (W.VTrajectory (k' + 1))
  rw [boundary_criticalChain_apply]
  let P₀ : W.VTrajectory (k' + 1) := VTrajectory.refl W hβ hβcard
  have hmem0 : P₀ ∈ Finset.univ.filter (fun P : W.VTrajectory (k' + 1) => P.init = β) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ P₀, rfl⟩
  rw [Finset.sum_eq_single P₀]
  · change P₀.weight R * K.incidence R P₀.term α = K.incidence R β α
    rw [VTrajectory.weight_refl (P := P₀) rfl R, one_mul, VTrajectory.refl_term]
  · intro P hP hne; rw [Finset.mem_filter] at hP
    by_cases hsub : α ⊂ P.term
    · have hlen0 : P.len = 0 := hgrad.len_eq_zero_of_init_eq_of_ssubset_term hpair hα
        (P := P.mapOfLe (V.sdiffSingleton_le α β)) hP.2 hsub
      exact (hne (VTrajectory.ext hlen0 fun i => by
        have hi : (i : ℕ) < P.len + 1 := i.isLt
        rw [show i = ⟨0, Nat.zero_lt_succ _⟩ from Fin.ext (by omega)]; exact hP.2)).elim
    · rw [K.incidence_eq_zero_of_not_ssubset R hsub, mul_zero]
  · intro hnot; exact (hnot hmem0).elim

private theorem cycle_eq_sum_criticalChain_aux
    (R : Type*) [CommRing R] (hfin : K.toPreAbstractSimplicialComplex.faces.Finite) :
    ∀ n : ℕ, ∀ (q : ℕ) [Fintype (K.RealizationCell q)]
      (V : K.toPreAbstractSimplicialComplex.FormanVectorField) (hgrad : V.IsGradient)
      [DecidablePred V.IsCritical], V.pairs.ncard = n →
      ∀ (z : TauCeti.OrderedSimplicialChain K R q),
      (∀ c : K.RealizationCell q, c ∈ z.support → V.IsCritical c.val.val ∨ c.val.val ∈ V.downSet) →
      (∀ (q' : ℕ) (hq : q = q' + 1),
        TauCeti.OrderedSimplicialChain.boundary R q' (hq ▸ z) = 0) →
      z = ∑ c : K.RealizationCell q with V.IsCritical c.val.val,
        z c • V.criticalChain hgrad hfin R q c.val.val := by
  classical
  intro n
  induction n with
  | zero =>
    intro q _ V hgrad _ hncard z _ _
    have hVempty : V.pairs = ∅ := (Set.ncard_eq_zero (finite_pairs V hfin)).mp hncard
    have hcrit_all : ∀ c : K.RealizationCell q, V.IsCritical c.val.val := fun c =>
      ⟨c.val.property, Or.inl fun a b hab => by rw [hVempty] at hab; exact hab.elim⟩
    rw [Finset.filter_true_of_mem fun c _ => hcrit_all c]
    simp_rw [criticalChain_eq_single_of_pairs_empty hgrad hfin R hVempty]
    ext d
    simp only [sum_apply, smul_apply, smul_eq_mul, Finsupp.single_apply]
    rw [Finset.sum_eq_single d (fun c _ hc => by simp [hc.symm])
      (fun h => (h (Finset.mem_univ _)).elim)]
    simp
  | succ m ih =>
    intro q _ V hgrad _ hncard z hsupp hcyc
    obtain ⟨⟨α, β⟩, hpair⟩ := Set.nonempty_of_ncard_ne_zero (by omega : V.pairs.ncard ≠ 0)
    let W := V.sdiffSingleton α β
    have hgradW : W.IsGradient := hgrad.sdiffSingleton α β
    have hWncard : W.pairs.ncard = m := by
      have hsub := Set.ncard_sdiff_singleton_of_mem hpair
      change W.pairs.ncard = V.pairs.ncard - 1 at hsub; omega
    by_cases hαempty : α = ∅
    · subst hαempty
      have hih := ih q W hgradW hWncard z (fun c hc => (hsupp c hc).imp
        (sdiffSingleton_empty_isCritical_iff V hpair c.val.val).mpr
        (sdiffSingleton_empty_mem_downSet_iff V β c.val.val).mpr) hcyc
      conv_lhs => rw [hih]
      refine Finset.sum_congr (Finset.ext fun c => ?_) fun c _ => ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact sdiffSingleton_empty_isCritical_iff V hpair c.val.val
      · rw [criticalChain_sdiffSingleton_empty]
    · have hαne : α.Nonempty := Finset.ne_empty_iff_nonempty.mp hαempty
      have hαK := V.lower_mem_of_nonempty hpair hαne; have hβK := V.upper_mem hpair
      let k' := α.card - 1
      have hαcard : α.card = k' + 1 := (Nat.sub_add_cancel (Finset.card_pos.mpr hαne)).symm
      have hβcard : β.card = (k' + 1) + 1 := by rw [← V.card_add_one_of_mem hpair, hαcard]
      by_cases hq1 : q = k' + 1
      · subst hq1
        let αcell : K.RealizationCell k' := ⟨⟨α, hαK⟩, hαcard⟩
        let βcell : K.RealizationCell (k' + 1) := ⟨⟨β, hβK⟩, hβcard⟩
        have hβ_critW := sdiffSingleton_isCritical_right V hpair hβK
        have hβ_not_critV : ¬ V.IsCritical β := fun hc =>
          V.not_isDownPaired_of_isCritical hc ⟨hβK, α, hαne, hpair⟩
        have hih := ih (k' + 1) W hgradW hWncard z (fun c hc => by
          by_cases hcβ : c = βcell
          · left; rw [hcβ]; exact hβ_critW
          · exact (hsupp c hc).imp (sdiffSingleton_isCritical_of_isCritical V hαne)
              (sdiffSingleton_mem_downSet_iff_of_ne V
                (fun heq => hcβ (Subtype.ext (Subtype.ext heq)))).mpr) hcyc
        let coeff (c : K.RealizationCell (k' + 1)) : R :=
          TauCeti.OrderedSimplicialChain.boundary R k'
            (W.criticalChain hgradW hfin R (k' + 1) c.val.val) αcell
        have hsum_split :
            (∑ c : K.RealizationCell (k' + 1) with W.IsCritical c.val.val,
              z c • W.criticalChain hgradW hfin R (k' + 1) c.val.val) =
            z βcell • W.criticalChain hgradW hfin R (k' + 1) β +
              ∑ c : K.RealizationCell (k' + 1) with V.IsCritical c.val.val,
                z c • W.criticalChain hgradW hfin R (k' + 1) c.val.val := by
          rw [← Finset.add_sum_erase _ _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ βcell, hβ_critW⟩)]
          congr 1; refine Finset.sum_congr (Finset.ext fun c => ?_) fun _ _ => rfl
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨hne, hw⟩ => (sdiffSingleton_isCritical_of_disjoint V α β c.val.property
            (fun heq => by have := congrArg Finset.card heq; rw [c.property, hαcard] at this; omega)
            (fun heq => hne (Subtype.ext (Subtype.ext heq)))).mp hw, fun hv =>
            ⟨fun h => hβ_not_critV (by
              have hcβ : c.val.val = β :=
                congrArg (fun x : K.RealizationCell (k' + 1) => x.val.val) h
              rw [← hcβ]; exact hv), sdiffSingleton_isCritical_of_isCritical V hαne hv⟩⟩
        have hbd_eq : 0 = z βcell * K.incidence R β α +
            ∑ c : K.RealizationCell (k' + 1) with V.IsCritical c.val.val, z c * coeff c := by
          have hbd_z : TauCeti.OrderedSimplicialChain.boundary R k' z αcell = 0 := by
            rw [hcyc k' rfl, zero_apply]
          rw [← hbd_z]; conv_lhs => rw [hih, hsum_split, map_add, map_smul, map_sum]
          simp only [add_apply, smul_apply, smul_eq_mul, sum_apply,
            map_smul]
          rw [boundary_criticalChain_beta_apply_alpha hgrad hfin R hpair hαK hβK hαcard hβcard]
        have hsq := K.incidence_sq_eq_one R hβK hαK (V.ssubset_of_mem hpair)
          (V.card_add_one_of_mem hpair).symm
        have hzβ : z βcell = ∑ c : K.RealizationCell (k' + 1) with V.IsCritical c.val.val,
            z c * (- K.incidence R β α * coeff c) := by
          have hmul := congrArg (fun x : R => - K.incidence R β α * x) hbd_eq
          simp only [mul_zero, mul_add, Finset.mul_sum] at hmul
          have h1 : - K.incidence R β α * (z βcell * K.incidence R β α) = - z βcell := by
            calc - K.incidence R β α * (z βcell * K.incidence R β α)
                = - (z βcell * (K.incidence R β α * K.incidence R β α)) := by ring
              _ = - z βcell := by rw [hsq]; ring
          rw [h1, eq_comm, neg_add_eq_zero] at hmul
          rw [hmul]; exact Finset.sum_congr rfl fun c _ => by ring
        calc z = z βcell • W.criticalChain hgradW hfin R (k' + 1) β +
                ∑ c : K.RealizationCell (k' + 1) with V.IsCritical c.val.val,
                  z c • W.criticalChain hgradW hfin R (k' + 1) c.val.val := hih.trans hsum_split
          _ = (∑ c : K.RealizationCell (k' + 1) with V.IsCritical c.val.val,
                z c • W.criticalChain hgradW hfin R (k' + 1) c.val.val) +
              ∑ c : K.RealizationCell (k' + 1) with V.IsCritical c.val.val,
                (z c * (- K.incidence R β α * coeff c)) •
                  W.criticalChain hgradW hfin R (k' + 1) β := by
              rw [hzβ, Finset.sum_smul]; exact add_comm _ _
          _ = ∑ c : K.RealizationCell (k' + 1) with V.IsCritical c.val.val,
                z c • V.criticalChain hgrad hfin R (k' + 1) c.val.val := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun c hc => ?_
              rw [Finset.mem_filter] at hc
              rw [criticalChain_split_sdiffSingleton hgrad hfin R hpair hαK hαcard hc.2,
                smul_add, smul_smul]
      · by_cases hq2 : q = k'
        · subst hq2; let αcell : K.RealizationCell k' := ⟨⟨α, hαK⟩, hαcard⟩
          have hα_critW := sdiffSingleton_isCritical_left V hpair hαK
          have hα_not_critV : ¬ V.IsCritical α := fun hc =>
            V.not_isUpPaired_of_isCritical hc ⟨hαK, β, hpair⟩
          have hzα : z αcell = 0 := by
            by_contra hnz
            rcases hsupp αcell (Finsupp.mem_support_iff.mpr hnz) with hc | hd
            · exact hα_not_critV hc
            · exact V.not_isDownPaired_of_isUpPaired ⟨hαK, β, hpair⟩ hd
          have hih := ih k' W hgradW hWncard z (fun c hc => (hsupp c hc).imp
            (sdiffSingleton_isCritical_of_isCritical V hαne)
            (sdiffSingleton_mem_downSet_iff_of_ne V fun heq => by
              have := congrArg Finset.card heq; rw [c.property, hβcard] at this; omega).mpr) hcyc
          conv_lhs => rw [hih]
          rw [← Finset.add_sum_erase _ _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ αcell, hα_critW⟩), hzα, zero_smul, zero_add]
          refine Finset.sum_congr (Finset.ext fun c => ?_) fun c _ => ?_
          · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun ⟨hne, hw⟩ => (sdiffSingleton_isCritical_of_disjoint V α β c.val.property
              (fun heq => hne (Subtype.ext (Subtype.ext heq)))
              (fun heq => by
                have := congrArg Finset.card heq; rw [c.property, hβcard] at this; omega)).mp
              hw, fun hv => ⟨fun h => hα_not_critV (by
                have hcα : c.val.val = α := congrArg (fun x : K.RealizationCell k' => x.val.val) h
                rw [← hcα]; exact hv), sdiffSingleton_isCritical_of_isCritical V hαne hv⟩⟩
          · rw [criticalChain_sdiffSingleton_of_beta_card_ne hgrad hfin R (by omega)]
        · have hc_ne : ∀ c : K.RealizationCell q, c.val.val ≠ α ∧ c.val.val ≠ β := fun c =>
            ⟨fun heq => by have := congrArg Finset.card heq; rw [c.property, hαcard] at this; omega,
             fun heq => by have := congrArg Finset.card heq; rw [c.property, hβcard] at this; omega⟩
          have hih := ih q W hgradW hWncard z (fun c hc => (hsupp c hc).imp
            (sdiffSingleton_isCritical_of_isCritical V hαne)
            (sdiffSingleton_mem_downSet_iff_of_ne V (hc_ne c).2).mpr) hcyc
          conv_lhs => rw [hih]
          refine Finset.sum_congr (Finset.ext fun c => ?_) fun c _ => ?_
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact sdiffSingleton_isCritical_of_disjoint V α β c.val.property (hc_ne c).1 (hc_ne c).2
          · rw [criticalChain_sdiffSingleton_of_beta_card_ne hgrad hfin R (by omega)]

/-- **Cycle reduction theorem**: any simplicial `q`-cycle supported on critical and down-paired
simplices is equal to the linear combination of critical chains `σ⃗^(V)` with coefficients given
by its coordinates on critical simplices. -/
theorem cycle_eq_sum_criticalChain
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [CommRing R] {q : ℕ}
    (z : TauCeti.OrderedSimplicialChain K R q)
    (hsupp : ∀ c : K.RealizationCell q, c ∈ z.support →
      V.IsCritical c.val.val ∨ c.val.val ∈ V.downSet)
    (hcyc : ∀ (q' : ℕ) (hq : q = q' + 1),
      TauCeti.OrderedSimplicialChain.boundary R q' (hq ▸ z) = 0) :
    z = ∑ᶠ c : {c : K.RealizationCell q // V.IsCritical c.val.val},
      z c.val • V.criticalChain hgrad hfin R q c.val.val.val := by
  classical
  have : Finite (K.RealizationCell q) := finite_realizationCell_of_finite hfin q
  let _ := Fintype.ofFinite (K.RealizationCell q)
  let _ := Fintype.ofFinite {c : K.RealizationCell q // V.IsCritical c.val.val}
  conv_lhs => rw [cycle_eq_sum_criticalChain_aux R hfin V.pairs.ncard q V hgrad rfl z hsupp hcyc]
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_subtype
    (Finset.univ.filter fun c : K.RealizationCell q => V.IsCritical c.val.val)
    (fun _ => Finset.mem_filter_univ _) _

end CycleReduction

section BoundaryCriticalChain

variable {ι : Type*} [LinearOrder ι] {K : _root_.AbstractSimplicialComplex ι}

private theorem boundary_cast_boundary (R : Type*) [CommRing R] {q q' : ℕ} (hq : q = q' + 1)
    (z : TauCeti.OrderedSimplicialChain K R (q + 1)) :
    TauCeti.OrderedSimplicialChain.boundary R q'
      (hq ▸ TauCeti.OrderedSimplicialChain.boundary R q z) = 0 := by
  subst hq; exact DFunLike.congr_fun (TauCeti.OrderedSimplicialChain.boundary_boundary R q') z

/-- Boundary of a critical chain expanded in terms of critical chains, with coefficients given by
evaluating the boundary at each critical `q`-cell. -/
theorem boundary_criticalChain_eq_sum
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [CommRing R] {q : ℕ} {τ : Finset ι} (hτ : V.IsCritical τ) :
    TauCeti.OrderedSimplicialChain.boundary R q (V.criticalChain hgrad hfin R (q + 1) τ) =
      ∑ᶠ σ : {c : K.RealizationCell q // V.IsCritical c.val.val},
        TauCeti.OrderedSimplicialChain.boundary R q
            (V.criticalChain hgrad hfin R (q + 1) τ) σ.val •
          V.criticalChain hgrad hfin R q σ.val.val.val := by
  refine cycle_eq_sum_criticalChain V hgrad hfin R
    (TauCeti.OrderedSimplicialChain.boundary R q (V.criticalChain hgrad hfin R (q + 1) τ)) ?_ ?_
  · intro c hc
    rcases V.isCritical_or_isUpPaired_or_isDownPaired c.val.property with hcr | hup | hdn
    · exact Or.inl hcr
    · exact (Finsupp.mem_support_iff.mp hc
        (boundary_criticalChain_apply_upSet V hgrad hfin R hτ c hup)).elim
    · exact Or.inr hdn
  · intro q' hq; exact boundary_cast_boundary R hq (V.criticalChain hgrad hfin R (q + 1) τ)

/-- **Boundary formula for critical chains**: for any critical `(q + 1)`-face `τ`,
`∂(τ⃗^(V))` equals the sum over critical `q`-cells `σ` of
`(∑ P, P.weight R * [P.term : σ]) • σ⃗^(V)`. -/
theorem boundary_criticalChain
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [CommRing R] {q : ℕ} {τ : Finset ι} (hτ : V.IsCritical τ) :
    TauCeti.OrderedSimplicialChain.boundary R q (V.criticalChain hgrad hfin R (q + 1) τ) =
      ∑ᶠ σ : {c : K.RealizationCell q // V.IsCritical c.val.val},
        (∑ᶠ P : {P : V.VTrajectory (q + 1) // P.init = τ},
          P.val.weight R * K.incidence R P.val.term σ.val.val.val) •
          V.criticalChain hgrad hfin R q σ.val.val.val := by
  classical
  have : Finite (V.VTrajectory (q + 1)) := hgrad.finite_vTrajectory hfin (q + 1)
  let _ : Fintype (V.VTrajectory (q + 1)) := Fintype.ofFinite _
  rw [boundary_criticalChain_eq_sum V hgrad hfin R hτ]
  congr 1; funext σ; congr 1
  rw [boundary_criticalChain_apply, finsum_eq_sum_of_fintype,
    Finset.sum_subtype (Finset.univ.filter fun P : V.VTrajectory (q + 1) => P.init = τ)
      (fun _ => Finset.mem_filter_univ _) _]

end BoundaryCriticalChain

section MorseBasisDuality

variable {ι : Type*} [LinearOrder ι] {K : _root_.AbstractSimplicialComplex ι}

omit [LinearOrder ι] in
private def coVTake {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (Q : V.CoVTrajectory q) (k : ℕ) (hk : k ≤ Q.len) : V.CoVTrajectory q where
  len := k
  beta i := Q.beta ⟨i, by have := i.isLt; omega⟩
  tau i := Q.tau ⟨i, lt_of_lt_of_le i.isLt hk⟩
  beta_mem _ := Q.beta_mem _
  tau_mem _ := Q.tau_mem _
  paired i := Q.paired ⟨i, lt_of_lt_of_le i.isLt hk⟩
  facet i := Q.facet ⟨i, lt_of_lt_of_le i.isLt hk⟩
  ne_step i := Q.ne_step ⟨i, lt_of_lt_of_le i.isLt hk⟩

omit [LinearOrder ι] in
private theorem coVTake_term {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (Q : V.CoVTrajectory q) (k : ℕ) (hk : k ≤ Q.len) :
    (coVTake Q k hk).term = Q.beta ⟨k, Nat.lt_succ_of_le hk⟩ := rfl

omit [LinearOrder ι] in
private def coVSnoc {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (Q : V.CoVTrajectory q) {τ γ : Finset ι} (hτ : τ ∈ K) (hτc : τ.card = q + 2)
    (hpair : (γ, τ) ∈ V.pairs) (hfac : Q.term ⊂ τ) (hne : Q.term ≠ γ) :
    V.CoVTrajectory q where
  len := Q.len + 1
  beta i := if h : (i : ℕ) ≤ Q.len then Q.beta ⟨i, Nat.lt_succ_of_le h⟩ else γ
  tau i := if h : (i : ℕ) < Q.len then Q.tau ⟨i, h⟩ else τ
  beta_mem i := by
    by_cases h : (i : ℕ) ≤ Q.len
    · rw [dite_eq_left h]; exact Q.beta_mem _
    · rw [dite_eq_right h]; have hcard := V.card_add_one_of_mem hpair
      exact ⟨V.lower_mem_of_nonempty hpair (Finset.card_pos.mp (by omega)), by omega⟩
  tau_mem i := by
    by_cases h : (i : ℕ) < Q.len
    · rw [dite_eq_left h]; exact Q.tau_mem _
    · rw [dite_eq_right h]; exact ⟨hτ, hτc⟩
  paired i := by
    have hi := i.isLt
    by_cases h : (i : ℕ) < Q.len
    · have h1 : (i.succ : ℕ) ≤ Q.len := by simp [Fin.val_succ]; omega
      rw [dite_eq_left h1, dite_eq_left h]; exact Q.paired ⟨i, h⟩
    · have h1 : ¬ (i.succ : ℕ) ≤ Q.len := by simp [Fin.val_succ]; omega
      rw [dite_eq_right h1, dite_eq_right h]; exact hpair
  facet i := by
    have hi := i.isLt
    by_cases h : (i : ℕ) < Q.len
    · have h1 : (i.castSucc : ℕ) ≤ Q.len := by simp [Fin.val_castSucc]; omega
      rw [dite_eq_left h1, dite_eq_left h]; exact Q.facet ⟨i, h⟩
    · have h1 : (i.castSucc : ℕ) ≤ Q.len := by simp [Fin.val_castSucc]; omega
      rw [dite_eq_left h1, dite_eq_right h,
        show (⟨(i.castSucc : ℕ), Nat.lt_succ_of_le h1⟩ : Fin (Q.len + 1)) = Fin.last Q.len from
          Fin.ext (by simp [Fin.val_castSucc]; omega)]
      exact hfac
  ne_step i := by
    have hi := i.isLt
    by_cases h : (i : ℕ) < Q.len
    · have h1 : (i.castSucc : ℕ) ≤ Q.len := by simp [Fin.val_castSucc]; omega
      have h2 : (i.succ : ℕ) ≤ Q.len := by simp [Fin.val_succ]; omega
      rw [dite_eq_left h1, dite_eq_left h2]; exact Q.ne_step ⟨i, h⟩
    · have h1 : (i.castSucc : ℕ) ≤ Q.len := by simp [Fin.val_castSucc]; omega
      have h2 : ¬ (i.succ : ℕ) ≤ Q.len := by simp [Fin.val_succ]; omega
      rw [dite_eq_left h1, dite_eq_right h2,
        show (⟨(i.castSucc : ℕ), Nat.lt_succ_of_le h1⟩ : Fin (Q.len + 1)) = Fin.last Q.len from
          Fin.ext (by simp [Fin.val_castSucc]; omega)]
      exact hne

omit [LinearOrder ι] in
private theorem coVSnoc_term {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (Q : V.CoVTrajectory q) {τ γ : Finset ι} (hτ : τ ∈ K) (hτc : τ.card = q + 2)
    (hpair : (γ, τ) ∈ V.pairs) (hfac : Q.term ⊂ τ) (hne : Q.term ≠ γ) :
    (coVSnoc Q hτ hτc hpair hfac hne).term = γ := by
  change (if _ : Q.len + 1 ≤ Q.len then _ else γ) = γ; rw [dite_eq_right (by omega)]

private theorem coVSnoc_weight {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (Q : V.CoVTrajectory q) {τ γ : Finset ι} (hτ : τ ∈ K) (hτc : τ.card = q + 2)
    (hpair : (γ, τ) ∈ V.pairs) (hfac : Q.term ⊂ τ) (hne : Q.term ≠ γ) (R : Type*) [Ring R] :
    (coVSnoc Q hτ hτc hpair hfac hne).weight R =
      Q.weight R * (- K.incidence R τ Q.term * K.incidence R τ γ) := by
  have hint : (coVSnoc Q hτ hτc hpair hfac hne).weightInt =
      Q.weightInt * (- K.incidence ℤ τ Q.term * K.incidence ℤ τ γ) := by
    change (∏ i : Fin (Q.len + 1), _) = (∏ i : Fin Q.len, _) * _
    rw [Fin.prod_univ_castSucc]; congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : (i.castSucc : ℕ) < Q.len := i.isLt
      have h2 : (i.castSucc.castSucc : ℕ) ≤ Q.len := by simp [Fin.val_castSucc]
      have h3 : (i.castSucc.succ : ℕ) ≤ Q.len := by simp [Fin.val_succ]
      dsimp only [coVSnoc]; rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3]; rfl
    · have h1 : ¬ ((Fin.last Q.len : Fin (Q.len + 1)) : ℕ) < Q.len := by simp
      have h2 : ((Fin.last Q.len : Fin (Q.len + 1)).castSucc : ℕ) ≤ Q.len := by simp
      have h3 : ¬ ((Fin.last Q.len : Fin (Q.len + 1)).succ : ℕ) ≤ Q.len := by simp
      dsimp only [coVSnoc]; rw [dite_eq_right h1, dite_eq_left h2, dite_eq_right h3]; rfl
  change ((coVSnoc Q hτ hτc hpair hfac hne).weightInt : R) =
    (Q.weightInt : R) * (- K.incidence R τ Q.term * K.incidence R τ γ)
  rw [hint, Int.cast_mul, Int.cast_mul, Int.cast_neg, K.incidence_int_cast R,
    K.incidence_int_cast R]

omit [LinearOrder ι] in
private theorem coVTake_last_fac {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (Q : V.CoVTrajectory q) (hpos : 0 < Q.len) {τ γ : Finset ι}
    (hpair : (γ, τ) ∈ V.pairs) (hterm : Q.term = γ) :
    (coVTake Q (Q.len - 1) (Nat.sub_le Q.len 1)).term ⊂ τ := by
  let idx : Fin Q.len := ⟨Q.len - 1, Nat.sub_lt hpos zero_lt_one⟩
  have hτ : Q.tau idx = τ := by
    apply V.pairUp_unique _ hpair
    have hp := Q.paired idx
    rwa [show idx.succ = Fin.last Q.len from Fin.ext (by simp [Fin.val_last, idx]; omega),
      ← CoVTrajectory.term_def, hterm] at hp
  rw [coVTake_term, ← hτ]; exact Q.facet idx

omit [LinearOrder ι] in
private theorem coVTake_last_ne {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (Q : V.CoVTrajectory q) (hpos : 0 < Q.len) {γ : Finset ι} (hterm : Q.term = γ) :
    (coVTake Q (Q.len - 1) (Nat.sub_le Q.len 1)).term ≠ γ := by
  let idx : Fin Q.len := ⟨Q.len - 1, Nat.sub_lt hpos zero_lt_one⟩
  rw [coVTake_term, ← hterm, CoVTrajectory.term_def,
    show Fin.last Q.len = idx.succ from Fin.ext (by simp [Fin.val_last, idx]; omega)]
  exact Q.ne_step idx

omit [LinearOrder ι] in
private theorem coVTake_snoc {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (Q : V.CoVTrajectory q) (hpos : 0 < Q.len) {τ γ : Finset ι}
    (hτ : τ ∈ K) (hτc : τ.card = q + 2) (hpair : (γ, τ) ∈ V.pairs) (hterm : Q.term = γ) :
    coVSnoc (coVTake Q (Q.len - 1) (Nat.sub_le Q.len 1)) hτ hτc hpair
      (coVTake_last_fac Q hpos hpair hterm) (coVTake_last_ne Q hpos hterm) = Q := by
  refine CoVTrajectory.ext (by simp [coVSnoc, coVTake]; omega) fun i => ?_
  have hi := i.isLt; simp only [coVSnoc, coVTake] at hi ⊢
  change (if h : (i : ℕ) ≤ Q.len - 1 then Q.beta ⟨i, by omega⟩ else γ) = Q.beta (Fin.cast _ i)
  by_cases h : (i : ℕ) ≤ Q.len - 1
  · rw [dite_eq_left h]; exact congrArg Q.beta (Fin.ext rfl)
  · rw [dite_eq_right h]; have heq : (i : ℕ) = Q.len := by omega
    exact hterm.symm.trans (congrArg Q.beta (Fin.ext (by simp [heq])))

omit [LinearOrder ι] in
private theorem coVSnoc_take {V : K.toPreAbstractSimplicialComplex.FormanVectorField} {q : ℕ}
    (Q : V.CoVTrajectory q) {τ γ : Finset ι} (hτ : τ ∈ K) (hτc : τ.card = q + 2)
    (hpair : (γ, τ) ∈ V.pairs) (hfac : Q.term ⊂ τ) (hne : Q.term ≠ γ) :
    let Q' := coVSnoc Q hτ hτc hpair hfac hne
    coVTake Q' (Q'.len - 1) (Nat.sub_le Q'.len 1) = Q := by
  intro Q'; refine CoVTrajectory.ext (by simp [coVTake, Q', coVSnoc]) fun i => ?_
  have hle : (i : ℕ) ≤ Q.len := by have := i.isLt; simp [coVTake, Q', coVSnoc] at this; omega
  change (if h : (i : ℕ) ≤ Q.len then Q.beta ⟨i, Nat.lt_succ_of_le h⟩ else γ) =
    Q.beta (Fin.cast _ i)
  rw [dite_eq_left hle]; exact congrArg Q.beta (Fin.ext rfl)

private theorem innerProd_coCriticalChain_upTilde
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [CommRing R] {q : ℕ} {σ α : K.RealizationCell q}
    (hσ : V.IsCritical σ.val.val) (hα : α.val.val ∈ V.upSet) :
    innerProd R (V.coCriticalChain hgrad hfin R q σ.val.val) (upTilde V R α) = 0 := by
  classical
  let βcell := upCell V hα; have hpair := upCell_paired V hα
  have : Finite (V.CoVTrajectory q) := hgrad.finite_coVTrajectory hfin q
  let _ := Fintype.ofFinite (V.CoVTrajectory q)
  have hsum_eq : innerProd R (V.coCriticalChain hgrad hfin R q σ.val.val) (upTilde V R α) =
      ∑ Q : V.CoVTrajectory q with Q.init = σ.val.val ∧ Q.term ⊂ βcell.val.val,
        Q.weight R * K.incidence R βcell.val.val Q.term := by
    rw [coCriticalChain_eq_sum_fintype, innerProd_sum_left]
    simp_rw [innerProd_smul_left, innerProd_single_left, one_mul, upTilde_apply_of_mem V hα]
    refine (Finset.sum_subset (fun Q hQ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ ⊢; exact hQ.1)
      fun Q hQ hnot => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hQ hnot
        exact mul_eq_zero_of_right _ (K.incidence_eq_zero_of_not_ssubset R (hnot hQ))).symm
  rw [hsum_eq]
  have hsq := K.incidence_sq_eq_one R βcell.val.property α.val.property (V.ssubset_of_mem hpair)
    (by rw [βcell.property, α.property])
  have hpos_of_term : ∀ Q : V.CoVTrajectory q,
      Q.init = σ.val.val → Q.term = α.val.val → 0 < Q.len := by
    intro Q hinit hterm; by_contra hz; have hlen0 : Q.len = 0 := by omega
    exact V.not_isUpPaired_of_isCritical
      ((hinit.symm.trans ((CoVTrajectory.init_eq_term_of_len_zero hlen0).trans hterm)) ▸ hσ) hα
  let inv : V.CoVTrajectory q → V.CoVTrajectory q := fun Q =>
    if Q.term = α.val.val then
      if 0 < Q.len then coVTake Q (Q.len - 1) (Nat.sub_le Q.len 1) else Q
    else if hfac : Q.term ⊂ βcell.val.val then
      if hne : Q.term ≠ α.val.val then
        coVSnoc Q βcell.val.property βcell.property hpair hfac hne
      else Q
    else Q
  have hzero : ∀ a b : R,
      a * (-b * K.incidence R βcell.val.val α.val.val) *
        K.incidence R βcell.val.val α.val.val + a * b = 0 :=
    fun a b => by
      calc a * (-b * K.incidence R βcell.val.val α.val.val) *
            K.incidence R βcell.val.val α.val.val + a * b
          = a * (-b * (K.incidence R βcell.val.val α.val.val *
              K.incidence R βcell.val.val α.val.val)) + a * b := by
            ring
        _ = 0 := by rw [hsq]; ring
  refine Finset.sum_involution (fun Q _ => inv Q) ?_ ?_ ?_ ?_
  · intro Q hQ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ; dsimp only [inv]
    by_cases hterm : Q.term = α.val.val
    · have hpos := hpos_of_term Q hQ.1 hterm
      rw [ite_eq_left hterm, ite_eq_left hpos]
      let Q0 := coVTake Q (Q.len - 1) (Nat.sub_le Q.len 1)
      have hwQ : Q.weight R =
          Q0.weight R * (- K.incidence R βcell.val.val Q0.term *
            K.incidence R βcell.val.val α.val.val) := by
        conv_lhs => rw [← coVTake_snoc Q hpos βcell.val.property βcell.property hpair hterm]
        exact coVSnoc_weight Q0 βcell.val.property βcell.property hpair _ _ R
      rw [hwQ, hterm]; exact hzero _ _
    · rw [ite_eq_right hterm, dite_eq_left hQ.2, dite_eq_left hterm, coVSnoc_term,
        coVSnoc_weight Q βcell.val.property βcell.property hpair hQ.2 hterm R, add_comm]
      exact hzero _ _
  · intro Q hQ _ hinv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ
    dsimp only [inv] at hinv
    by_cases hterm : Q.term = α.val.val
    · have hpos := hpos_of_term Q hQ.1 hterm; rw [ite_eq_left hterm, ite_eq_left hpos] at hinv
      have hlen := congrArg CoVTrajectory.len hinv; change Q.len - 1 = Q.len at hlen; omega
    · rw [ite_eq_right hterm, dite_eq_left hQ.2, dite_eq_left hterm] at hinv
      have hlen := congrArg CoVTrajectory.len hinv; change Q.len + 1 = Q.len at hlen; omega
  · intro Q hQ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ; dsimp only [inv]
    by_cases hterm : Q.term = α.val.val
    · have hpos := hpos_of_term Q hQ.1 hterm; rw [ite_eq_left hterm, ite_eq_left hpos]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ.1, coVTake_last_fac Q hpos hpair hterm⟩
    · rw [ite_eq_right hterm, dite_eq_left hQ.2, dite_eq_left hterm]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hQ.1, by rw [coVSnoc_term]; exact V.ssubset_of_mem hpair⟩
  · intro Q hQ; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hQ; dsimp only [inv]
    by_cases hterm : Q.term = α.val.val
    · have hpos := hpos_of_term Q hQ.1 hterm
      rw [ite_eq_left hterm, ite_eq_left hpos, ite_eq_right (coVTake_last_ne Q hpos hterm),
        dite_eq_left (coVTake_last_fac Q hpos hpair hterm),
        dite_eq_left (coVTake_last_ne Q hpos hterm)]
      exact coVTake_snoc Q hpos βcell.val.property βcell.property hpair hterm
    · rw [ite_eq_right hterm, dite_eq_left hQ.2, dite_eq_left hterm]
      let Q1 := coVSnoc Q βcell.val.property βcell.property hpair hQ.2 hterm
      have ht1 : Q1.term = α.val.val := coVSnoc_term ..
      have hp1 : 0 < Q1.len := by simp [Q1, coVSnoc]
      rw [ite_eq_left ht1, ite_eq_left hp1]
      exact coVSnoc_take Q βcell.val.property βcell.property hpair hQ.2 hterm

private theorem innerProd_coCriticalChain_criticalChain
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [CommRing R] {q : ℕ} {σ c : K.RealizationCell q}
    (hσ : V.IsCritical σ.val.val) (hc : V.IsCritical c.val.val) :
    innerProd R (V.coCriticalChain hgrad hfin R q σ.val.val)
      (V.criticalChain hgrad hfin R q c.val.val) = if c = σ then 1 else 0 := by
  classical
  have : Finite (K.RealizationCell q) := finite_realizationCell_of_finite hfin q
  let _ := Fintype.ofFinite (K.RealizationCell q)
  have hzero : ∀ d : K.RealizationCell q, d ≠ σ →
      V.coCriticalChain hgrad hfin R q σ.val.val d *
        V.criticalChain hgrad hfin R q c.val.val d = 0 := by
    intro d hne
    by_cases h1 : d ∈ (V.coCriticalChain hgrad hfin R q σ.val.val).support
    · rcases V.coCriticalChain_support_subset hgrad hfin R h1 with hds | hup
      · exact (hne (Subtype.ext (Subtype.ext hds))).elim
      · suffices V.criticalChain hgrad hfin R q c.val.val d = 0 by rw [this, mul_zero]
        by_contra hnz
        rcases V.criticalChain_support_subset hgrad hfin R (Finsupp.mem_support_iff.mpr hnz) with
          hdc | hdn
        · exact V.not_isUpPaired_of_isCritical (hdc ▸ hc) hup
        · exact V.not_isDownPaired_of_isUpPaired hup hdn
    · rw [Finsupp.notMem_support_iff.mp h1, zero_mul]
  rw [innerProd_eq_sum_fintype, Finset.sum_eq_single σ (fun d _ hd => hzero d hd)
    (fun h => (h (Finset.mem_univ _)).elim)]
  by_cases hcs : c = σ
  · subst hcs; rw [ite_eq_left rfl, V.coCriticalChain_apply_self hgrad hfin R hσ c.property,
      V.criticalChain_apply_self hgrad hfin R hc c.property, mul_one]
  · rw [ite_eq_right hcs]
    suffices V.criticalChain hgrad hfin R q c.val.val σ = 0 by rw [this, mul_zero]
    by_contra hnz
    rcases V.criticalChain_support_subset hgrad hfin R (Finsupp.mem_support_iff.mpr hnz) with
      hdc | hdn
    · exact hcs (Subtype.ext (Subtype.ext hdc)).symm
    · exact V.not_isDownPaired_of_isCritical hσ hdn

private theorem innerProd_coCriticalChain_morseBasis
    {V : K.toPreAbstractSimplicialComplex.FormanVectorField}
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [CommRing R] {q : ℕ} {σ : K.RealizationCell q}
    (hσ : V.IsCritical σ.val.val) (c : K.RealizationCell q) :
    innerProd R (V.coCriticalChain hgrad hfin R q σ.val.val) (V.morseBasis hgrad hfin R q c) =
      if c = σ then 1 else 0 := by
  classical
  rw [morseBasis_apply]
  by_cases hc : V.IsCritical c.val.val
  · rw [ite_eq_left hc]; exact innerProd_coCriticalChain_criticalChain hgrad hfin R hσ hc
  · have hcs : c ≠ σ := fun h => hc (h ▸ hσ)
    rw [ite_eq_right hc, ite_eq_right hcs]
    by_cases hup : c.val.val ∈ V.upSet
    · rw [ite_eq_left hup]; exact innerProd_coCriticalChain_upTilde hgrad hfin R hσ hup
    · rw [ite_eq_right hup, innerProd_single_right, mul_one]
      by_contra hnz
      rcases V.coCriticalChain_support_subset hgrad hfin R (Finsupp.mem_support_iff.mpr hnz) with
        hce | hcup
      · exact hcs (Subtype.ext (Subtype.ext hce))
      · exact hup hcup

/-- **Critical coordinate via co-critical inner product**: for any critical `q`-cell `σ` and any
`q`-chain `ξ`, the `σ`-coordinate of `ξ` in the discrete Morse basis equals `⟨σ⃖^(V), ξ⟩`. -/
theorem morseBasis_repr_critical
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [CommRing R] {q : ℕ} {σ : K.RealizationCell q}
    (hσ : V.IsCritical σ.val.val) (ξ : TauCeti.OrderedSimplicialChain K R q) :
    ((V.morseBasis hgrad hfin R q).repr ξ) σ =
      innerProd R (V.coCriticalChain hgrad hfin R q σ.val.val) ξ := by
  classical
  have : Finite (K.RealizationCell q) := finite_realizationCell_of_finite hfin q
  let _ := Fintype.ofFinite (K.RealizationCell q)
  conv_rhs => rw [← (V.morseBasis hgrad hfin R q).sum_repr ξ]
  rw [innerProd_sum_right]
  simp_rw [innerProd_smul_right, innerProd_coCriticalChain_morseBasis hgrad hfin R hσ]
  rw [Finset.sum_eq_single σ (fun c _ hne => by simp [hne]) (fun h => (h (Finset.mem_univ _)).elim)]
  simp

end MorseBasisDuality

section TraceCancellation

variable {ι : Type*} [LinearOrder ι] {K : _root_.AbstractSimplicialComplex ι}

private theorem morseBasis_repr_boundary_basis
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [CommRing R] {q : ℕ} {c β : K.RealizationCell (q + 1)}
    (hβ : β.val.val ∈ V.downSet) :
    ((V.morseBasis hgrad hfin R q).repr
      (TauCeti.OrderedSimplicialChain.boundary R q (V.morseBasis hgrad hfin R (q + 1) c)))
      (V.downCell hβ) = if c = β then 1 else 0 := by
  classical
  let α := V.downCell hβ
  have hα_nc : ¬ V.IsCritical α.val.val :=
    fun h => V.not_isUpPaired_of_isCritical h (V.downCell_upSet hβ)
  rw [morseBasis_apply]
  by_cases hc : V.IsCritical c.val.val
  · have hcb : c ≠ β := fun h => V.not_isDownPaired_of_isCritical hc (h ▸ hβ)
    rw [ite_eq_left hc, ite_eq_right hcb]
    have : Finite (K.RealizationCell q) := finite_realizationCell_of_finite hfin q
    let _ := Fintype.ofFinite {c : K.RealizationCell q // V.IsCritical c.val.val}
    rw [boundary_criticalChain_eq_sum V hgrad hfin R hc, finsum_eq_sum_of_fintype, map_sum]
    simp only [sum_apply, map_smul, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hσα : σ.val ≠ α := fun h => hα_nc (h ▸ σ.property)
    have hmb : V.criticalChain hgrad hfin R q σ.val.val.val =
        V.morseBasis hgrad hfin R q σ.val := by
      rw [morseBasis_apply, ite_eq_left σ.property]
    rw [hmb, Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right hσα.symm, mul_zero]
  · rw [ite_eq_right hc]
    by_cases hup : c.val.val ∈ V.upSet
    · have hcb : c ≠ β := fun h => V.not_isDownPaired_of_isUpPaired hup (h ▸ hβ)
      rw [ite_eq_left hup, ite_eq_right hcb]
      have hbd_up : TauCeti.OrderedSimplicialChain.boundary R q (upTilde V R c) = 0 := by
        have h : upTilde V R c = TauCeti.OrderedSimplicialChain.boundary R (q + 1)
            (Finsupp.single (V.upCell hup) 1) := by
          ext d; rw [upTilde_apply_of_mem V hup d, boundary_single_apply_incidence]
        rw [h, ← LinearMap.comp_apply, TauCeti.OrderedSimplicialChain.boundary_boundary,
          LinearMap.zero_apply]
      rw [hbd_up, map_zero, zero_apply]
    · rw [ite_eq_right hup]
      have hdn : c.val.val ∈ V.downSet := by
        rcases V.isCritical_or_isUpPaired_or_isDownPaired c.val.property with h1 | h2 | h3
        · exact (hc h1).elim
        · exact (hup h2).elim
        · exact h3
      let αc := V.downCell hdn; have hαc_up := V.downCell_upSet hdn
      have hbd : TauCeti.OrderedSimplicialChain.boundary R q (Finsupp.single c 1) =
          V.morseBasis hgrad hfin R q αc := by
        have hnc : ¬ V.IsCritical αc.val.val := fun h => V.not_isUpPaired_of_isCritical h hαc_up
        rw [morseBasis_apply, ite_eq_right hnc, ite_eq_left hαc_up]
        ext d; rw [boundary_single_apply_incidence, upTilde_apply_of_mem V hαc_up d,
          V.upCell_downCell hdn]
      rw [hbd, Module.Basis.repr_self, Finsupp.single_apply]
      have hiff : αc = α ↔ c = β := by
        refine ⟨fun heq => Subtype.ext (Subtype.ext ?_), fun heq => by subst heq; rfl⟩
        have h1 := V.downCell_paired hdn; change (αc.val.val, c.val.val) ∈ V.pairs at h1
        rw [heq] at h1; exact V.pairUp_unique h1 (V.downCell_paired hβ)
      by_cases h : αc = α
      · rw [ite_eq_left h.symm, ite_eq_left (hiff.mp h)]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right (fun hc => h (hiff.mpr hc))]

/-- Auxiliary coordinate transfer between a down-paired `(q + 1)`-cell `β` and its paired
up-paired `q`-cell `V⁻¹(β)` under the boundary operator. -/
theorem chainMap_downPaired_diag_aux
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [CommRing R] {q : ℕ} {β : K.RealizationCell (q + 1)}
    (hβ : β.val.val ∈ V.downSet) (x : TauCeti.OrderedSimplicialChain K R (q + 1)) :
    ((V.morseBasis hgrad hfin R (q + 1)).repr x) β =
      ((V.morseBasis hgrad hfin R q).repr
        (TauCeti.OrderedSimplicialChain.boundary R q x)) (V.downCell hβ) := by
  classical
  have : Finite (K.RealizationCell (q + 1)) := finite_realizationCell_of_finite hfin (q + 1)
  let _ := Fintype.ofFinite (K.RealizationCell (q + 1))
  conv_rhs => rw [← (V.morseBasis hgrad hfin R (q + 1)).sum_repr x]
  rw [map_sum, map_sum, sum_apply]
  simp_rw [map_smul, smul_apply, smul_eq_mul,
    morseBasis_repr_boundary_basis V hgrad hfin R hβ]
  rw [Finset.sum_eq_single β (fun c _ hne => by simp [hne]) (fun h => (h (Finset.mem_univ _)).elim)]
  simp

/-- **Diagonal cancellation between paired cells**: for any chain map `φ` on `C_#(K; R)` and any
up-paired `q`-cell `α`, the diagonal entry of `φ_{q+1}` at `V(α)` in the Morse basis equals the
diagonal entry of `φ_q` at `α`. -/
theorem chainMap_downPaired_diag_eq
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [CommRing R]
    (φ : ∀ q, TauCeti.OrderedSimplicialChain K R q →ₗ[R] TauCeti.OrderedSimplicialChain K R q)
    (hcomm : ∀ q, TauCeti.OrderedSimplicialChain.boundary R q ∘ₗ φ (q + 1) =
      φ q ∘ₗ TauCeti.OrderedSimplicialChain.boundary R q)
    {q : ℕ} {α : K.RealizationCell q} (hα : α.val.val ∈ V.upSet) :
    (V.morseBasis hgrad hfin R (q + 1)).repr (φ (q + 1) (Finsupp.single (V.upCell hα) 1))
        (V.upCell hα) =
      (V.morseBasis hgrad hfin R q).repr (φ q (upTilde V R α)) α := by
  have hβ : (V.upCell hα).val.val ∈ V.downSet :=
    ⟨(V.upCell hα).val.property, α.val.val,
      (K.isRelLowerSet_faces α.val.property).1, V.upCell_paired hα⟩
  have hup : TauCeti.OrderedSimplicialChain.boundary R q (Finsupp.single (V.upCell hα) 1) =
      upTilde V R α := by ext d; rw [boundary_single_apply_incidence, upTilde_apply_of_mem V hα d]
  rw [chainMap_downPaired_diag_aux V hgrad hfin R hβ,
    ← LinearMap.comp_apply (TauCeti.OrderedSimplicialChain.boundary R q), hcomm q,
    LinearMap.comp_apply, V.downCell_upCell hα, hup]

end TraceCancellation

section HopfTraceFormula

open CategoryTheory

variable {ι : Type*} [LinearOrder ι] {K : _root_.AbstractSimplicialComplex ι}

omit [LinearOrder ι] in
private theorem downSet_realizationCell_zero_empty
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (c : K.RealizationCell 0) : c.val.val ∉ V.downSet := by
  rintro ⟨_, α, hαne, hpair⟩
  have hcard := V.card_add_one_of_mem hpair; have hc := c.property
  have hαpos := Finset.card_pos.mpr hαne; omega

omit [LinearOrder ι] in
private theorem upSet_realizationCell_top_empty
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (d : ℕ) (hdim : ∀ σ ∈ K, σ.card ≤ d + 1) (c : K.RealizationCell d) :
    c.val.val ∉ V.upSet := by
  intro hup
  have hle := hdim _ (V.upCell hup).val.property; have hc := (V.upCell hup).property; omega

/-- **Combinatorial Hopf trace formula**: for any chain endomorphism `φ` on a finite simplicial
complex `K` of dimension at most `d` equipped with a gradient discrete vector field `V`, the
alternating sum of traces equals the alternating sum of critical-chain inner-product traces
`∑ (-1)^q ∑_{σ critical} ⟨σ⃖^(V), φ_q(σ⃗^(V))⟩`. -/
theorem combinatorial_hopf_trace_formula
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [CommRing R]
    (d : ℕ) (hdim : ∀ σ ∈ K, σ.card ≤ d + 1)
    (φ : ∀ q, TauCeti.OrderedSimplicialChain K R q →ₗ[R] TauCeti.OrderedSimplicialChain K R q)
    (hcomm : ∀ q, TauCeti.OrderedSimplicialChain.boundary R q ∘ₗ φ (q + 1) =
      φ q ∘ₗ TauCeti.OrderedSimplicialChain.boundary R q) :
    ∑ q ∈ Finset.range (d + 1), (-1 : R) ^ q * LinearMap.trace R _ (φ q) =
      ∑ q ∈ Finset.range (d + 1), (-1 : R) ^ q *
        ∑ᶠ σ : {c : K.RealizationCell q // V.IsCritical c.val.val},
          innerProd R (V.coCriticalChain hgrad hfin R q σ.val.val.val)
            (φ q (V.criticalChain hgrad hfin R q σ.val.val.val)) := by
  classical
  let C : ℕ → R := fun q => ∑ᶠ σ : {c : K.RealizationCell q // V.IsCritical c.val.val},
    innerProd R (V.coCriticalChain hgrad hfin R q σ.val.val.val)
      (φ q (V.criticalChain hgrad hfin R q σ.val.val.val))
  let U : ℕ → R := fun q =>
    have := finite_realizationCell_of_finite hfin q; let _ := Fintype.ofFinite (K.RealizationCell q)
    ∑ c : K.RealizationCell q with c.val.val ∈ V.upSet,
      (V.morseBasis hgrad hfin R q).repr (φ q (upTilde V R c)) c
  let D : ℕ → R := fun q =>
    have := finite_realizationCell_of_finite hfin q; let _ := Fintype.ofFinite (K.RealizationCell q)
    ∑ c : K.RealizationCell q with c.val.val ∈ V.downSet,
      (V.morseBasis hgrad hfin R q).repr (φ q (Finsupp.single c 1)) c
  have htrace : ∀ q, LinearMap.trace R _ (φ q) = C q + U q + D q := by
    intro q
    have := finite_realizationCell_of_finite hfin q; let _ := Fintype.ofFinite (K.RealizationCell q)
    rw [LinearMap.trace_eq_matrix_trace R (V.morseBasis hgrad hfin R q) (φ q)]
    change ∑ c : K.RealizationCell q,
        LinearMap.toMatrix (V.morseBasis hgrad hfin R q) (V.morseBasis hgrad hfin R q) (φ q) c c =
      C q + U q + D q
    have hsplit : ∀ c : K.RealizationCell q,
        LinearMap.toMatrix (V.morseBasis hgrad hfin R q) (V.morseBasis hgrad hfin R q) (φ q) c c =
          (if V.IsCritical c.val.val then
            innerProd R (V.coCriticalChain hgrad hfin R q c.val.val)
              (φ q (V.criticalChain hgrad hfin R q c.val.val)) else 0) +
          (if c.val.val ∈ V.upSet then
            (V.morseBasis hgrad hfin R q).repr (φ q (upTilde V R c)) c else 0) +
          (if c.val.val ∈ V.downSet then
            (V.morseBasis hgrad hfin R q).repr (φ q (Finsupp.single c 1)) c else 0) := by
      intro c; rw [LinearMap.toMatrix_apply, morseBasis_apply]
      rcases V.isCritical_or_isUpPaired_or_isDownPaired c.val.property with hcr | hup | hdn
      · have hnu : c.val.val ∉ V.upSet := fun h => V.not_isUpPaired_of_isCritical hcr h
        have hnd : c.val.val ∉ V.downSet := fun h => V.not_isDownPaired_of_isCritical hcr h
        rw [ite_eq_left hcr, ite_eq_left hcr, ite_eq_right hnu, ite_eq_right hnd,
          add_zero, add_zero, morseBasis_repr_critical V hgrad hfin R hcr]
      · have hup' : c.val.val ∈ V.upSet := hup
        have hnc : ¬ V.IsCritical c.val.val := fun h => V.not_isUpPaired_of_isCritical h hup'
        have hnd : c.val.val ∉ V.downSet := fun h => V.not_isDownPaired_of_isUpPaired hup' h
        rw [ite_eq_right hnc, ite_eq_left hup', ite_eq_right hnc, ite_eq_left hup',
          ite_eq_right hnd, zero_add, add_zero]
      · have hdn' : c.val.val ∈ V.downSet := hdn
        have hnc : ¬ V.IsCritical c.val.val := fun h => V.not_isDownPaired_of_isCritical h hdn'
        have hnu : c.val.val ∉ V.upSet := fun h => V.not_isDownPaired_of_isUpPaired h hdn'
        rw [ite_eq_right hnc, ite_eq_right hnu, ite_eq_right hnc, ite_eq_right hnu,
          ite_eq_left hdn', zero_add, zero_add]
    simp_rw [hsplit, Finset.sum_add_distrib]
    conv_lhs => rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter]
    conv_rhs =>
      dsimp only [C, U, D]; rw [finsum_eq_sum_of_fintype]
      rw [← Finset.sum_subtype
        (Finset.univ.filter fun c : K.RealizationCell q => V.IsCritical c.val.val)
        (fun _ => Finset.mem_filter_univ _) (fun c : K.RealizationCell q =>
          innerProd R (V.coCriticalChain hgrad hfin R q c.val.val)
            (φ q (V.criticalChain hgrad hfin R q c.val.val)))]
  have hDU : ∀ q, D (q + 1) = U q := by
    intro q; dsimp only [D, U]
    have := finite_realizationCell_of_finite hfin q; let _ := Fintype.ofFinite (K.RealizationCell q)
    have := finite_realizationCell_of_finite hfin (q + 1)
    let _ := Fintype.ofFinite (K.RealizationCell (q + 1))
    refine (Finset.sum_bij (fun (α : K.RealizationCell q) hα =>
        V.upCell (Finset.mem_filter.mp hα).2) ?_ ?_ ?_ ?_).symm
    · intro α hα; rw [Finset.mem_filter] at hα ⊢
      exact ⟨Finset.mem_univ _, ⟨(V.upCell hα.2).val.property, α.val.val,
        (K.isRelLowerSet_faces α.val.property).1, V.upCell_paired hα.2⟩⟩
    · intro α₁ h₁ α₂ h₂ heq; rw [Finset.mem_filter] at h₁ h₂
      have hdn : ∀ {β₁ β₂ : K.RealizationCell (q + 1)} (hb1 : β₁.val.val ∈ V.downSet)
          (hb2 : β₂.val.val ∈ V.downSet), β₁ = β₂ → V.downCell hb1 = V.downCell hb2 := by
        rintro β₁ β₂ hb1 hb2 rfl; rfl
      exact (V.downCell_upCell h₁.2).symm.trans ((hdn _ _ heq).trans (V.downCell_upCell h₂.2))
    · intro β hβ; rw [Finset.mem_filter] at hβ
      exact ⟨V.downCell hβ.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.downCell_upSet hβ.2⟩,
        V.upCell_downCell hβ.2⟩
    · intro α hα; rw [Finset.mem_filter] at hα
      exact (chainMap_downPaired_diag_eq V hgrad hfin R φ hcomm hα.2).symm
  have hD0 : D 0 = 0 := Finset.sum_eq_zero fun c hc =>
    (downSet_realizationCell_zero_empty V c (Finset.mem_filter.mp hc).2).elim
  have hUd : U d = 0 := Finset.sum_eq_zero fun c hc =>
    (upSet_realizationCell_top_empty V d hdim c (Finset.mem_filter.mp hc).2).elim
  have hcancel : ∀ n, ∑ q ∈ Finset.range (n + 1), (-1 : R) ^ q * (U q + D q) =
      (-1 : R) ^ n * U n + D 0 := fun n => by
    induction n with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih, hDU k]; ring
  have hlhs : (∑ q ∈ Finset.range (d + 1), (-1 : R) ^ q * LinearMap.trace R _ (φ q)) =
      ∑ q ∈ Finset.range (d + 1), ((-1 : R) ^ q * C q + (-1 : R) ^ q * (U q + D q)) :=
    Finset.sum_congr rfl fun q _ => by rw [htrace q]; ring
  rw [hlhs, Finset.sum_add_distrib, hcancel d, hUd, hD0, mul_zero, zero_add, add_zero]

/-- **Combinatorial Hopf trace formula (chain-complex morphism form)**: for any endomorphism
`Φ : TauCeti.orderedSimplicialChainComplex K R ⟶ TauCeti.orderedSimplicialChainComplex K R` on a
finite simplicial complex `K` of dimension at most `d`, the alternating sum of traces equals the
alternating sum of critical-chain inner-product traces. -/
theorem combinatorial_hopf_trace_formula_hom
    (V : K.toPreAbstractSimplicialComplex.FormanVectorField)
    (hgrad : V.IsGradient) (hfin : K.toPreAbstractSimplicialComplex.faces.Finite)
    (R : Type*) [CommRing R]
    (d : ℕ) (hdim : ∀ σ ∈ K, σ.card ≤ d + 1)
    (Φ : TauCeti.orderedSimplicialChainComplex K R ⟶
      TauCeti.orderedSimplicialChainComplex K R) :
    ∑ q ∈ Finset.range (d + 1), (-1 : R) ^ q * LinearMap.trace R _ (Φ.f q).hom =
      ∑ q ∈ Finset.range (d + 1), (-1 : R) ^ q *
        ∑ᶠ σ : {c : K.RealizationCell q // V.IsCritical c.val.val},
          innerProd R (V.coCriticalChain hgrad hfin R q σ.val.val.val)
            (((eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) R q)).toLinearEquiv.conj
              (Φ.f q).hom) (V.criticalChain hgrad hfin R q σ.val.val.val)) := by
  let e := fun q => (eqToIso (TauCeti.orderedSimplicialChainComplex_X (K := K) R q)).toLinearEquiv
  simp_rw [← fun q => LinearMap.trace_conj' (Φ.f q).hom (e q)]
  refine combinatorial_hopf_trace_formula V hgrad hfin R d hdim
    (fun q => (e q).conj (Φ.f q).hom) (fun q => ?_)
  have hc : (eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R (q + 1)).symm ≫
        Φ.f (q + 1) ≫ eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R (q + 1))) ≫
        ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary (K := K) R q) =
      ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary (K := K) R q) ≫
        (eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R q).symm ≫ Φ.f q ≫
          eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R q)) := by
    simpa only [TauCeti.orderedSimplicialChainComplex_d, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id] using
      eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R (q + 1)).symm ≫=
        (Φ.comm (q + 1) q =≫ eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := K) R q))
  exact congrArg ModuleCat.Hom.hom hc

end HopfTraceFormula

end PreAbstractSimplicialComplex.FormanVectorField

end
