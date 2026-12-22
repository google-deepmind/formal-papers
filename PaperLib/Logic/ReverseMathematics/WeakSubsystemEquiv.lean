module

public import PaperLib.Logic.ReverseMathematics.ElementaryCut

/-!
# Reverse-Mathematics Equivalences over $\mathsf{RCA}_0^*$ and $\mathsf{RCA}_0$

This module formalizes three core reverse-mathematics equivalences over arbitrary exponential
second-order arithmetic structures $(M, \mathcal{S})$ in $\mathcal{L}_2^{\mathrm{exp}}$:

1. **Hirst--Yokoyama Theorem** ($\mathsf{RT}^1_{<\infty} \leftrightarrow \mathsf{B}\Sigma^0_2$
   over $\mathsf{RCA}_0^*$): `ModelsRT1Infty` is equivalent to `ModelsBSigma 2` over
   `ModelsRCA0Star`, implies `ModelsISigma 1` and `ModelsRCA0`, and fails in
   `(ElemCut, ElemCut.Delta1Def)`.
2. **Arithmetical Comprehension via Ranges of Injections**: over `ModelsRCA0`, `ModelsACA0`,
   `ModelsSigma1CA`, and `ModelsRangeOfInjections` are equivalent (`modelsACA0_tfae`).
3. **König's Lemma for Finitely Branching Coded Trees in $\mathsf{ACA}_0$**: every model of
   `ModelsACA0` satisfies `ModelsISigma n` for all $n \in \mathbb{N}$, every infinite prefix-closed
   coded $r$-ary tree admits a coded infinite branch, and every set $A \in \mathcal{S}$ of coded
   $r$-ary sequences of arbitrarily large lengths admits a coded limit branch.

## Main declarations

- `ModelsRT1Infty`, `modelsBSigma_two_iff_modelsRT1Infty`, `ModelsRT1Infty.modelsISigma_one`,
  `ModelsRT1Infty.modelsRCA0`, `modelsRT1Infty_nat_univ`, `not_modelsRT1Infty_elemCut`.
- `ModelsRangeOfInjections`, `ModelsSigma1CA`, `modelsACA0_tfae`,
  `modelsACA0_iff_modelsRangeOfInjections`, `modelsRangeOfInjections_nat_univ`,
  `not_modelsRangeOfInjections_nat_singleton_succGraph`.
- `ModelsACA0.modelsISigma`, `IsCodedSeqM`, `IsSeqPrefixM`, `IsInfPrefixClosedTreeM`,
  `ModelsACA0.exists_limit_of_infCodedSeqSet`, `ModelsACA0.exists_infinite_branch_of_finBranchTree`,
  `isInfPrefixClosedTreeM_nat_binary`, `not_isInfPrefixClosedTreeM_empty`.

## References

* Stephen G. Simpson (2009), Subsystems of Second Order Arithmetic (2nd ed., Cambridge
  University Press), for L2 syntax/semantics, RCA₀, ACA₀, Σ⁰₁-CA / ranges of injections, and
  König's lemma in ACA₀.
* Stephen G. Simpson and Rick L. Smith (1986), Factorization of polynomials and Σ⁰₁ induction,
  Annals of Pure and Applied Logic 31, 289–306, for L2^exp, RCA₀*, and elementary-cut
  nonstandard models.
* Saharon Shelah (1988), Primitive recursive bounds for van der Waerden numbers, Journal of the
  American Mathematical Society 1(3), 683–697, for the single-induction proof of Hales–Jewett
  and finite van der Waerden in IΣ⁰₁.
* Jeffry L. Hirst (1987), Combinatorics in Subsystems of Second Order Arithmetic (PhD thesis,
  Pennsylvania State University), for the equivalence RT¹_{<∞} ↔ BΣ⁰₂ (refined to RCA₀* by Keita
  Yokoyama)
-/

@[expose] public section

private theorem comp_snoc {α β : Type*} {m : ℕ} (f : β → α) (g : Fin m → β) (a : β) :
    (fun i ↦ f (Fin.snoc (α := fun _ ↦ β) g a i)) = Fin.snoc (fun i ↦ f (g i)) (f a) := by
  ext j; cases j using Fin.lastCases <;> simp

section HirstYokoyama

/-- Infinite pigeonhole principle $\mathsf{RT}^1_{<\infty}$ on $(M, \mathcal{S})$: every coded
$r$-coloring ($r > 0$) attains some color $i < r$ unboundedly often. -/
def ModelsRT1Infty (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ∀ r : M, 0 < r → ∀ c : M → M, IsCodedFun M 𝒮 c → (∀ x, c x < r) →
    ∃ i < r, ∀ b : M, ∃ x : M, b ≤ x ∧ c x = i

/-- Definitional unfolding of `ModelsRT1Infty`. -/
theorem modelsRT1Infty_def (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsRT1Infty M 𝒮 = (∀ r : M, 0 < r → ∀ c : M → M, IsCodedFun M 𝒮 c → (∀ x, c x < r) →
      ∃ i < r, ∀ b : M, ∃ x : M, b ≤ x ∧ c x = i) := rfl

variable {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}

theorem modelsRT1Infty_iff :
    ModelsRT1Infty M 𝒮 ↔ ∀ r : M, 0 < r → ∀ c : M → M, IsCodedFun M 𝒮 c → (∀ x, c x < r) →
      ∃ i < r, ∀ b : M, ∃ x : M, b ≤ x ∧ c x = i := Iff.rfl

/-- $\mathsf{B}\Sigma^0_2$ implies $\mathsf{RT}^1_{<\infty}$ over $\mathsf{RCA}_0^*$. -/
theorem ModelsBSigma.modelsRT1Infty (hRCA : ModelsRCA0Star M 𝒮) (hB2 : ModelsBSigma 2 M 𝒮) :
    ModelsRT1Infty M 𝒮 := by
  intro r _ c hc hcr
  by_contra hno; push Not at hno
  let G : Set M := {p : M | ∃ x : M, p = ExpArith.mPair x (c x)}
  let φ : L2Formula 2 1 :=
    (L2Formula.imp (.le (.var (Fin.last 1).castSucc.castSucc) (.var (Fin.last 2).castSucc))
      (.imp (ExpArith.mPairEqFormula (.var (Fin.last 2).castSucc)
          (.var (Fin.last 0).castSucc.castSucc.castSucc) (.var (Fin.last 3)))
        (.not (.mem 0 (.var (Fin.last 3)))))).all.all
  have hφ : φ.IsSigma 2 :=
    .of_isPi <| .all <| .all_isSigma0 <|
      .imp (.le _ _) (.imp (ExpArith.isSigma0_mPairEqFormula _ _ _) (.not (.mem _ _)))
  have hev : ∀ i b : M, φ.Holds (Fin.snoc (Fin.snoc Fin.elim0 i) b) (fun _ ↦ G) ↔
      ∀ x : M, b ≤ x → c x ≠ i := fun i b ↦ by
    simp only [φ, L2Formula.holds_all, L2Formula.holds_imp, L2Formula.holds_le,
      ExpArith.holds_mPairEqFormula_iff hRCA.1, L2Formula.holds_not, L2Formula.holds_mem,
      L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc, G, Set.mem_ofPred_eq]
    exact ⟨fun h x hbx hcx ↦ h x (ExpArith.mPair x i) hbx rfl ⟨x, by rw [hcx]⟩,
      fun h x p hbx hmp ⟨x', hx'⟩ ↦
        let ⟨rfl, hc'⟩ := ExpArith.mPair_injective hRCA.1 (hmp.trans hx'); h x hbx hc'.symm⟩
  obtain ⟨B, hB⟩ := hB2 φ hφ Fin.elim0 (fun _ ↦ G) (fun _ ↦ hc) r fun i hi ↦
    let ⟨b, hb⟩ := hno i hi; ⟨b, (hev i b).mpr hb⟩
  obtain ⟨b, hbB, hne⟩ := hB (c B) (hcr B)
  exact (hev (c B) b).mp hne B (le_of_lt hbB) rfl

/-- $\mathsf{RT}^1_{<\infty}$ implies $\mathsf{B}\Sigma^0_1$ over $\mathsf{RCA}_0^*$. -/
theorem ModelsRT1Infty.modelsBSigma_one (hRCA : ModelsRCA0Star M 𝒮) (hRT1 : ModelsRT1Infty M 𝒮) :
    ModelsBSigma 1 M 𝒮 := by
  classical
  intro m k φ hφ v S hS a hall
  obtain ⟨θ, hθ, hiff⟩ := exists_single_ex_of_isSigma1 hRCA.1 hφ
  let ρ : Fin (m + 3) → Fin (m + 5) :=
    Fin.snoc (Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (m + 1)).castSucc.castSucc.castSucc) (Fin.last (m + 3)).castSucc) (Fin.last (m + 4))
  let wit : L2Formula (m + 3) k :=
    L2Formula.bdExLt (.var (Fin.last (m + 2)))
      (L2Formula.bdExLt (.var (Fin.last (m + 2)).castSucc) (θ.renameVars ρ))
  have hwit : wit.IsSigma0 := .bdExLt _ (.bdExLt _ (hθ.renameVars ρ))
  have hwit_ev : ∀ s x : M, wit.Holds (Fin.snoc (Fin.snoc (Fin.snoc v a) x) s) S ↔
      ∃ y < s, ∃ p < s, θ.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) y) p) S := fun s x ↦ by
    simp only [wit, L2Formula.holds_bdExLt, L2Formula.holds_renameVars, L2Term.eval_var,
      ρ, comp_snoc, Function.comp_def, Fin.snoc_last, Fin.snoc_castSucc]
  let ρx : Fin (m + 3) → Fin (m + 4) :=
    Fin.snoc (Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc.castSucc)
      (Fin.last m).castSucc.castSucc.castSucc) (Fin.last (m + 3)))
      (Fin.last (m + 1)).castSucc.castSucc
  let ρi : Fin (m + 3) → Fin (m + 3) :=
    Fin.snoc (Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc)
      (Fin.last m).castSucc.castSucc) (Fin.last (m + 2))) (Fin.last (m + 1)).castSucc
  let gr : L2Formula (m + 3) k :=
    (L2Formula.and (L2Formula.lt (.var (Fin.last (m + 2))) (.var (Fin.last m).castSucc.castSucc))
      (.and (wit.renameVars ρi).not
        (L2Formula.bdAllLt (.var (Fin.last (m + 2))) (wit.renameVars ρx)))).or
    (L2Formula.and (.eq (.var (Fin.last (m + 2))) (.var (Fin.last m).castSucc.castSucc))
      (L2Formula.bdAllLt (.var (Fin.last m).castSucc.castSucc) (wit.renameVars ρx)))
  have hgr : gr.IsSigma0 :=
    (L2Formula.IsSigma0.and (.lt _ _) (.and (hwit.renameVars ρi).not
      (.bdAllLt _ (hwit.renameVars ρx)))).or
    (L2Formula.IsSigma0.and (.eq _ _) (.bdAllLt _ (hwit.renameVars ρx)))
  let v0 : Fin (m + 1) → M := Fin.snoc v a
  have hgr_ev : ∀ s i : M, gr.Holds (Fin.snoc (Fin.snoc v0 s) i) S ↔
      (i < a ∧ ¬ (∃ y < s, ∃ p < s, θ.Holds (Fin.snoc (Fin.snoc (Fin.snoc v i) y) p) S) ∧
        ∀ x < i, ∃ y < s, ∃ p < s, θ.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) y) p) S) ∨
      (i = a ∧ ∀ x < a, ∃ y < s, ∃ p < s, θ.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) y) p) S) := by
    intro s i
    simp only [gr, L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_lt, L2Formula.holds_eq,
      L2Formula.holds_not, L2Formula.holds_bdAllLt, L2Formula.holds_renameVars, L2Term.eval_var,
      v0, ρi, ρx, comp_snoc, Function.comp_def, Fin.snoc_last, Fin.snoc_castSucc, hwit_ev]
  have hex_unique : ∀ s : M, ∃! i : M, gr.Holds (Fin.snoc (Fin.snoc v0 s) i) S := by
    intro s
    have huniq : ∀ i₁ i₂ : M, gr.Holds (Fin.snoc (Fin.snoc v0 s) i₁) S →
        gr.Holds (Fin.snoc (Fin.snoc v0 s) i₂) S → i₁ = i₂ := fun i₁ i₂ h1 h2 ↦ by
      rcases (hgr_ev s i₁).mp h1 with ⟨hi1, hno1, hlt1⟩ | ⟨rfl, hall1⟩
      · rcases (hgr_ev s i₂).mp h2 with ⟨hi2, hno2, hlt2⟩ | ⟨rfl, hall2⟩
        · rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
          · exact absurd (hlt2 i₁ hlt) hno1
          · rfl
          · exact absurd (hlt1 i₂ hgt) hno2
        · exact absurd (hall2 i₁ hi1) hno1
      · rcases (hgr_ev s i₂).mp h2 with ⟨hi2, hno2, _⟩ | ⟨rfl, _⟩
        · exact absurd (hall1 i₂ hi2) hno2
        · rfl
    by_cases hfail : ∃ x < a, ¬ (∃ y < s, ∃ p < s,
        θ.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) y) p) S)
    · let bad : L2Formula (m + 3) k :=
        (L2Formula.lt (.var (Fin.last (m + 2))) (.var (Fin.last m).castSucc.castSucc)).and
          (wit.renameVars ρi).not
      have hbad_ev : ∀ x : M, bad.Holds (Fin.snoc (Fin.snoc v0 s) x) S ↔
          x < a ∧ ¬ (∃ y < s, ∃ p < s, θ.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) y) p) S) := by
        intro x
        simp only [bad, L2Formula.holds_and, L2Formula.holds_lt, L2Formula.holds_not,
          L2Formula.holds_renameVars, L2Term.eval_var, v0, ρi, comp_snoc, Function.comp_def,
          Fin.snoc_last, Fin.snoc_castSucc, hwit_ev]
      obtain ⟨x₀, hx₀, hmin⟩ := exists_least_sigma0 hRCA.1 bad
        (.and (.lt _ _) (hwit.renameVars ρi).not) (Fin.snoc v0 s) S hS
        (let ⟨x, hxa, hnx⟩ := hfail; ⟨x, (hbad_ev x).mpr ⟨hxa, hnx⟩⟩)
      obtain ⟨hx₀a, hnx₀⟩ := (hbad_ev x₀).mp hx₀
      have hgx₀ : gr.Holds (Fin.snoc (Fin.snoc v0 s) x₀) S :=
        (hgr_ev s x₀).mpr (Or.inl ⟨hx₀a, hnx₀, fun x hxx₀ ↦ by
          by_contra hnx; exact hmin x hxx₀ ((hbad_ev x).mpr ⟨lt_trans hxx₀ hx₀a, hnx⟩)⟩)
      exact ⟨x₀, hgx₀, fun i hi ↦ huniq i x₀ hi hgx₀⟩
    · push Not at hfail
      exact ⟨a, (hgr_ev s a).mpr (Or.inr ⟨rfl, hfail⟩),
        fun i hi ↦ huniq i a hi ((hgr_ev s a).mpr (Or.inr ⟨rfl, hfail⟩))⟩
  let c : M → M := fun s ↦ Classical.choose (hex_unique s)
  have hc_spec : ∀ s : M, gr.Holds (Fin.snoc (Fin.snoc v0 s) (c s)) S :=
    fun s ↦ (Classical.choose_spec (hex_unique s)).1
  have hc_coded : IsCodedFun M 𝒮 c :=
    hRCA.isCodedFun_of_delta1 gr gr (.of_isSigma0 hgr) (.of_isSigma0 hgr) v0 S hS c
      (fun s i ↦ ⟨fun h ↦ ((Classical.choose_spec (hex_unique s)).2 i h).symm,
        fun h ↦ h ▸ hc_spec s⟩) (fun _ _ ↦ Iff.rfl)
  obtain ⟨i, hi, hunb⟩ := hRT1 (a + 1) (lt_of_le_of_lt zero_le (ExpArith.lt_add_one a)) c hc_coded
    fun s ↦ by
      rcases (hgr_ev s (c s)).mp (hc_spec s) with ⟨hlt, _, _⟩ | ⟨heq, _⟩
      · exact lt_trans hlt (ExpArith.lt_add_one a)
      · rw [heq]; exact ExpArith.lt_add_one a
  rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hi) with hia | hieq
  · obtain ⟨y₀, hy₀⟩ := hall i hia; obtain ⟨p₀, hp₀⟩ := (hiff _ S).mp hy₀
    obtain ⟨s, hs, hcs⟩ := hunb (y₀ + p₀ + 1)
    rcases (hgr_ev s i).mp (hcs ▸ hc_spec s) with ⟨_, hno, _⟩ | ⟨heq, _⟩
    · exact (hno ⟨y₀, lt_of_lt_of_le (lt_of_le_of_lt le_self_add (ExpArith.lt_add_one _)) hs,
        p₀, lt_of_lt_of_le (lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _)) hs, hp₀⟩).elim
    · exact absurd heq (ne_of_lt hia)
  · obtain ⟨s, _, hcs⟩ := hunb 0
    rcases (hgr_ev s a).mp ((hcs.trans hieq) ▸ hc_spec s) with ⟨hlt, _, _⟩ | ⟨_, hall_s⟩
    · exact absurd hlt (lt_irrefl a)
    · exact ⟨s, fun x hxa ↦
        let ⟨y, hys, p, _, hθp⟩ := hall_s x hxa; ⟨y, hys, (hiff _ S).mpr ⟨p, hθp⟩⟩⟩

private theorem exists_best_witness_sigma0 (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ}
    (θ' : L2Formula (m + 3) k) (hθ' : θ'.IsSigma0) (v : Fin m → M) (S : Fin k → Set M)
    (hS : ∀ j, S j ∈ 𝒮) :
    ∃ (bestEq : L2Formula (m + 3) k) (B : M → M → M), bestEq.IsSigma0 ∧
      (∀ x s u : M, bestEq.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) s) u) S ↔ B x s = u) ∧
      (∀ x s : M, B x s ≤ s) ∧
      (∀ x s : M, B x s = s ∨ ∀ q < s, θ'.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) (B x s)) q) S) ∧
      (∀ x s w₀ : M, (∀ q : M, θ'.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) w₀) q) S) →
        B x s ≤ w₀) := by
  classical
  let ρq : Fin (m + 3) → Fin (m + 4) :=
    Fin.snoc (Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc.castSucc)
      (Fin.last m).castSucc.castSucc.castSucc) (Fin.last (m + 2)).castSucc) (Fin.last (m + 3))
  let good : L2Formula (m + 3) k :=
    (L2Formula.eq (.var (Fin.last (m + 2))) (.var (Fin.last (m + 1)).castSucc)).or
      (L2Formula.bdAllLt (.var (Fin.last (m + 1)).castSucc) (θ'.renameVars ρq))
  have hgood : good.IsSigma0 := .or (.eq _ _) (.bdAllLt _ (hθ'.renameVars ρq))
  have hgood_ev : ∀ x s w : M, good.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) s) w) S ↔
      w = s ∨ ∀ q < s, θ'.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) w) q) S := fun x s w ↦ by
    simp only [good, L2Formula.holds_or, L2Formula.holds_eq, L2Formula.holds_bdAllLt,
      L2Formula.holds_renameVars, L2Term.eval_var, ρq, comp_snoc, Function.comp_def, Fin.snoc_last,
      Fin.snoc_castSucc]
  let ρw : Fin (m + 3) → Fin (m + 4) :=
    Fin.snoc (Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc.castSucc)
      (Fin.last m).castSucc.castSucc.castSucc) (Fin.last (m + 1)).castSucc.castSucc)
      (Fin.last (m + 3))
  let bestEq : L2Formula (m + 3) k :=
    (L2Formula.le (.var (Fin.last (m + 2))) (.var (Fin.last (m + 1)).castSucc)).and
      (good.and (L2Formula.bdAllLt (.var (Fin.last (m + 2))) (good.renameVars ρw).not))
  have hbestEq : bestEq.IsSigma0 :=
    .and (.le _ _) (.and hgood (.bdAllLt _ (hgood.renameVars ρw).not))
  have hbestEq_ev : ∀ x s u : M, bestEq.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) s) u) S ↔
      u ≤ s ∧ (u = s ∨ ∀ q < s, θ'.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) u) q) S) ∧
        ∀ w < u, ¬ (w = s ∨ ∀ q < s, θ'.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) w) q) S) := by
    intro x s u
    simp only [bestEq, L2Formula.holds_and, L2Formula.holds_le, L2Formula.holds_bdAllLt,
      L2Formula.holds_not, L2Formula.holds_renameVars, L2Term.eval_var, ρw, comp_snoc,
      Function.comp_def, Fin.snoc_last, Fin.snoc_castSucc, hgood_ev]
  have hbest_ex : ∀ x s : M, ∃! u : M, bestEq.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) s) u) S := by
    intro x s
    obtain ⟨u, hu, hmin⟩ := exists_least_sigma0 hI0 good hgood (Fin.snoc (Fin.snoc v x) s) S hS
      ⟨s, (hgood_ev x s s).mpr (Or.inl rfl)⟩
    have hbu : bestEq.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) s) u) S :=
      (hbestEq_ev x s u).mpr ⟨by
        by_contra h; exact hmin s (not_le.mp h) ((hgood_ev x s s).mpr (Or.inl rfl)),
        (hgood_ev x s u).mp hu, fun w hwu hw ↦ hmin w hwu ((hgood_ev x s w).mpr hw)⟩
    refine ⟨u, hbu, fun u' hu' ↦ ?_⟩
    obtain ⟨_, hgu', hminu'⟩ := (hbestEq_ev x s u').mp hu'
    rcases lt_trichotomy u' u with hlt | rfl | hgt
    · exact absurd hgu' (((hbestEq_ev x s u).mp hbu).2.2 u' hlt)
    · rfl
    · exact absurd ((hbestEq_ev x s u).mp hbu).2.1 (hminu' u hgt)
  let B : M → M → M := fun x s ↦ Classical.choose (hbest_ex x s)
  have hB_spec : ∀ x s : M, bestEq.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) s) (B x s)) S :=
    fun x s ↦ (Classical.choose_spec (hbest_ex x s)).1
  exact ⟨bestEq, B, hbestEq, fun x s u ↦
      ⟨fun h ↦ ((Classical.choose_spec (hbest_ex x s)).2 u h).symm, fun h ↦ h ▸ hB_spec x s⟩,
    fun x s ↦ ((hbestEq_ev x s (B x s)).mp (hB_spec x s)).1,
    fun x s ↦ ((hbestEq_ev x s (B x s)).mp (hB_spec x s)).2.1,
    fun x s w₀ hw₀ ↦ by
      by_contra hlt
      exact ((hbestEq_ev x s (B x s)).mp (hB_spec x s)).2.2 w₀ (not_le.mp hlt)
        (Or.inr fun q _ ↦ hw₀ q)⟩

private theorem exists_argmax_coded (hRCA : ModelsRCA0Star M 𝒮) {m k : ℕ}
    (bestEq : L2Formula (m + 3) k) (hbestEq : bestEq.IsSigma0) (v : Fin m → M)
    (S : Fin k → Set M) (hS : ∀ j, S j ∈ 𝒮) (B : M → M → M)
    (hB_iff : ∀ x s u : M, bestEq.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) s) u) S ↔ B x s = u)
    (hB_le : ∀ x s : M, B x s ≤ s) {a : M} (hapos : 0 < a) :
    ∃ c : M → M, IsCodedFun M 𝒮 c ∧ (∀ s : M, c s < a) ∧
      ∀ s : M, ∀ x < a, B x s ≤ B (c s) s := by
  classical
  let ρbi : Fin (m + 3) → Fin (m + 4) :=
    Fin.snoc (Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (m + 2)).castSucc) (Fin.last (m + 1)).castSucc.castSucc) (Fin.last (m + 3))
  let ρbx : Fin (m + 3) → Fin (m + 6) :=
    Fin.snoc (Fin.snoc (Fin.snoc
      (fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (m + 4)).castSucc) (Fin.last (m + 1)).castSucc.castSucc.castSucc.castSucc)
      (Fin.last (m + 5))
  let gr : L2Formula (m + 3) k :=
    (L2Formula.lt (.var (Fin.last (m + 2))) (.var (Fin.last m).castSucc.castSucc)).and
      (L2Formula.bdExLe (.var (Fin.last (m + 1)).castSucc)
        ((bestEq.renameVars ρbi).and
          ((L2Formula.bdAllLt (.var (Fin.last m).castSucc.castSucc.castSucc)
              (L2Formula.bdExLe (.var (Fin.last (m + 3)).castSucc) (bestEq.renameVars ρbx))).and
            (L2Formula.bdAllLt (.var (Fin.last (m + 2)).castSucc)
              (L2Formula.bdExLt (.var (Fin.last (m + 3)).castSucc) (bestEq.renameVars ρbx))))))
  have hgr : gr.IsSigma0 :=
    .and (.lt _ _) (.bdExLe _ (.and (hbestEq.renameVars ρbi)
      (.and (.bdAllLt _ (.bdExLe _ (hbestEq.renameVars ρbx)))
        (.bdAllLt _ (.bdExLt _ (hbestEq.renameVars ρbx))))))
  let v0 : Fin (m + 1) → M := Fin.snoc v a
  have hgr_ev : ∀ s i : M, gr.Holds (Fin.snoc (Fin.snoc v0 s) i) S ↔
      i < a ∧ (∀ x < a, B x s ≤ B i s) ∧ (∀ x < i, B x s < B i s) := fun s i ↦ by
    simp only [gr, L2Formula.holds_and, L2Formula.holds_lt, L2Formula.holds_bdExLe,
      L2Formula.holds_bdAllLt, L2Formula.holds_bdExLt, L2Formula.holds_renameVars, L2Term.eval_var,
      v0, ρbi, ρbx, comp_snoc, Function.comp_def, Fin.snoc_last, Fin.snoc_castSucc, hB_iff]
    exact ⟨fun ⟨hia, u, _, hiu, hle, hlt⟩ ↦
        ⟨hia, fun x hxa ↦ let ⟨w, hwu, hxw⟩ := hle x hxa; hiu ▸ hxw ▸ hwu,
          fun x hxi ↦ let ⟨w, hwu, hxw⟩ := hlt x hxi; hiu ▸ hxw ▸ hwu⟩,
      fun ⟨hia, hle, hlt⟩ ↦ ⟨hia, B i s, hB_le i s, rfl, fun x hxa ↦ ⟨B x s, hle x hxa, rfl⟩,
        fun x hxi ↦ ⟨B x s, hlt x hxi, rfl⟩⟩⟩
  have hex_unique : ∀ s : M, ∃! i : M, gr.Holds (Fin.snoc (Fin.snoc v0 s) i) S := by
    intro s
    let ρm : Fin (m + 3) → Fin (m + 4) :=
      Fin.snoc (Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc.castSucc)
        (Fin.last (m + 3))) (Fin.last (m + 1)).castSucc.castSucc) (Fin.last (m + 2)).castSucc
    let hasVal : L2Formula (m + 3) k :=
      L2Formula.bdExLt (.var (Fin.last m).castSucc.castSucc) (bestEq.renameVars ρm)
    have hhasVal_ev : ∀ u : M, hasVal.Holds (Fin.snoc (Fin.snoc v0 s) u) S ↔
        ∃ x < a, B x s = u := fun u ↦ by
      simp only [hasVal, L2Formula.holds_bdExLt, L2Formula.holds_renameVars, L2Term.eval_var,
        v0, ρm, comp_snoc, Function.comp_def, Fin.snoc_last, Fin.snoc_castSucc, hB_iff]
    obtain ⟨Mval, _, hMval_ex, hMval_max⟩ := exists_greatest_sigma0 hRCA.1 hasVal
      (.bdExLt _ (hbestEq.renameVars ρm)) (Fin.snoc v0 s) S hS (s + 1)
      ⟨B 0 s, ExpArith.lt_add_one_iff.mpr (hB_le 0 s), (hhasVal_ev _).mpr ⟨0, hapos, rfl⟩⟩
    obtain ⟨x₀, hx₀a, hx₀eq⟩ := (hhasVal_ev Mval).mp hMval_ex
    let attains : L2Formula (m + 4) k :=
      (L2Formula.lt (.var (Fin.last (m + 3))) (.var (Fin.last m).castSucc.castSucc.castSucc)).and
        (bestEq.renameVars ρm)
    have hattains_ev : ∀ x : M, attains.Holds (Fin.snoc (Fin.snoc (Fin.snoc v0 s) Mval) x) S ↔
        x < a ∧ B x s = Mval := fun x ↦ by
      simp only [attains, L2Formula.holds_and, L2Formula.holds_lt, L2Formula.holds_renameVars,
        L2Term.eval_var, v0, ρm, comp_snoc, Function.comp_def, Fin.snoc_last, Fin.snoc_castSucc,
        hB_iff]
    obtain ⟨i₀, hi₀, hi₀_min⟩ := exists_least_sigma0 hRCA.1 attains
      (.and (.lt _ _) (hbestEq.renameVars ρm)) (Fin.snoc (Fin.snoc v0 s) Mval) S hS
      ⟨x₀, (hattains_ev x₀).mpr ⟨hx₀a, hx₀eq⟩⟩
    obtain ⟨hi₀a, hi₀eq⟩ := (hattains_ev i₀).mp hi₀
    have hle_all : ∀ x < a, B x s ≤ B i₀ s := fun x hxa ↦ by
      rw [hi₀eq]; by_contra hgt
      exact hMval_max (B x s) (ExpArith.lt_add_one_iff.mpr (hB_le x s)) (not_le.mp hgt)
        ((hhasVal_ev (B x s)).mpr ⟨x, hxa, rfl⟩)
    have hlt_prev : ∀ x < i₀, B x s < B i₀ s := fun x hxi ↦
      lt_of_le_of_ne (hle_all x (lt_trans hxi hi₀a)) fun heq ↦
        hi₀_min x hxi ((hattains_ev x).mpr ⟨lt_trans hxi hi₀a, heq.trans hi₀eq⟩)
    refine ⟨i₀, (hgr_ev s i₀).mpr ⟨hi₀a, hle_all, hlt_prev⟩, fun j hj ↦ ?_⟩
    obtain ⟨hja, hjle, hjlt⟩ := (hgr_ev s j).mp hj
    rcases lt_trichotomy j i₀ with hlt | rfl | hgt
    · exact absurd (hjle i₀ hi₀a) (not_le_of_gt (hlt_prev j hlt))
    · rfl
    · exact absurd (hle_all j hja) (not_le_of_gt (hjlt i₀ hgt))
  let c : M → M := fun s ↦ Classical.choose (hex_unique s)
  have hc_spec : ∀ s : M, gr.Holds (Fin.snoc (Fin.snoc v0 s) (c s)) S :=
    fun s ↦ (Classical.choose_spec (hex_unique s)).1
  exact ⟨c, hRCA.isCodedFun_of_delta1 gr gr (.of_isSigma0 hgr) (.of_isSigma0 hgr) v0 S hS c
      (fun s i ↦ ⟨fun h ↦ ((Classical.choose_spec (hex_unique s)).2 i h).symm,
        fun h ↦ h ▸ hc_spec s⟩) (fun _ _ ↦ Iff.rfl),
    fun s ↦ ((hgr_ev s (c s)).mp (hc_spec s)).1,
    fun s ↦ ((hgr_ev s (c s)).mp (hc_spec s)).2.1⟩

/-- $\mathsf{RT}^1_{<\infty}$ implies $\mathsf{B}\Sigma^0_2$ over $\mathsf{RCA}_0^*$. -/
theorem ModelsRT1Infty.modelsBSigma_two (hRCA : ModelsRCA0Star M 𝒮) (hRT1 : ModelsRT1Infty M 𝒮) :
    ModelsBSigma 2 M 𝒮 := by
  have hB1 : ModelsBSigma 1 M 𝒮 := hRT1.modelsBSigma_one hRCA
  intro m k φ hφ v S hS a hall
  rcases eq_or_lt_of_le (zero_le : (0 : M) ≤ a) with ha0 | hapos
  · exact ⟨0, fun x hx ↦ absurd (ha0 ▸ hx) (not_lt_of_ge zero_le)⟩
  obtain ⟨θ, hθ, hiff⟩ := exists_ex_all_of_isSigma2 hRCA.1 hφ
  let ρθ : Fin (m + 4) → Fin (m + 5) :=
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
      (fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc)
      (Fin.last m).castSucc.castSucc.castSucc.castSucc)
      (Fin.last (m + 3)).castSucc) (Fin.last (m + 4))) (Fin.last (m + 2)).castSucc.castSucc
  let θ' : L2Formula (m + 3) k :=
    L2Formula.bdAllLe (.var (Fin.last (m + 1)).castSucc)
      (L2Formula.bdAllLe (.var (Fin.last (m + 1)).castSucc.castSucc)
        (.imp (ExpArith.mPairEqFormula (.var (Fin.last (m + 3)).castSucc) (.var (Fin.last (m + 4)))
            (.var (Fin.last (m + 1)).castSucc.castSucc.castSucc))
          (θ.renameVars ρθ)))
  have hθ' : θ'.IsSigma0 :=
    .bdAllLe _ (.bdAllLe _ (.imp (ExpArith.isSigma0_mPairEqFormula _ _ _) (hθ.renameVars ρθ)))
  have hθ'_ev : ∀ x w q : M, θ'.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) w) q) S ↔
      ∀ y ≤ w, ∀ p ≤ w, ExpArith.mPair y p = w →
        θ.Holds (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v x) y) p) q) S := fun x w q ↦ by
    simp only [θ', L2Formula.holds_bdAllLe, L2Formula.holds_imp,
      ExpArith.holds_mPairEqFormula_iff hRCA.1, L2Formula.holds_renameVars, L2Term.eval_var,
      ρθ, comp_snoc, Function.comp_def, Fin.snoc_last, Fin.snoc_castSucc]
  have hall_w : ∀ x < a, ∃ w : M, ∀ q : M, θ'.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) w) q) S := by
    intro x hxa; obtain ⟨y, hy⟩ := hall x hxa; obtain ⟨p, hp⟩ := (hiff _ S).mp hy
    refine ⟨ExpArith.mPair y p, fun q ↦ (hθ'_ev x _ q).mpr fun y' _ p' _ hmp ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := ExpArith.mPair_injective hRCA.1 hmp; exact hp q
  obtain ⟨bestEq, B, hbestEq, hB_iff, hB_le, hB_good, hB_le_true⟩ :=
    exists_best_witness_sigma0 hRCA.1 θ' hθ' v S hS
  obtain ⟨c, hc_coded, hc_lt, hc_max⟩ :=
    exists_argmax_coded hRCA bestEq hbestEq v S hS B hB_iff hB_le hapos
  obtain ⟨i, hia, hunb⟩ := hRT1 a hapos c hc_coded hc_lt
  obtain ⟨wi, hwi⟩ := hall_w i hia
  refine ⟨wi + 1, fun x hxa ↦ ?_⟩
  have hex_x : ∃ w ≤ wi, ∀ q : M, θ'.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) w) q) S := by
    by_contra hno; push Not at hno
    obtain ⟨Q, hQ⟩ := hB1 θ'.not (.of_isSigma0 hθ'.not) (Fin.snoc v x) S hS (wi + 1)
      fun w hw ↦ hno w (ExpArith.lt_add_one_iff.mp hw)
    obtain ⟨s, hs, hcs⟩ := hunb (Q + wi + 1)
    have hBxs_le : B x s ≤ wi := le_trans (hcs ▸ hc_max s x hxa) (hB_le_true i s wi hwi)
    rcases hB_good x s with heq | hallq
    · exact not_lt_of_ge (heq ▸ hBxs_le)
        (lt_of_lt_of_le (lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _)) hs)
    · obtain ⟨q, hqQ, hnq⟩ := hQ (B x s) (ExpArith.lt_add_one_iff.mpr hBxs_le)
      exact hnq (hallq q
        (lt_of_lt_of_le (lt_trans hqQ (lt_of_le_of_lt le_self_add (ExpArith.lt_add_one _))) hs))
  obtain ⟨w, hwwi, hθw⟩ := hex_x
  obtain ⟨y, p, hyw, hpw, hmp⟩ := ExpArith.exists_mPair_eq hRCA.1 w
  exact ⟨y, ExpArith.lt_add_one_iff.mpr (le_trans hyw hwwi),
    (hiff _ S).mpr ⟨p, fun q ↦ (hθ'_ev x w q).mp (hθw q) y hyw p hpw hmp⟩⟩

/-- **Hirst--Yokoyama Theorem**: over $\mathsf{RCA}_0^*$, $\mathsf{B}\Sigma^0_2$ is equivalent to
$\mathsf{RT}^1_{<\infty}$. -/
theorem modelsBSigma_two_iff_modelsRT1Infty (hRCA : ModelsRCA0Star M 𝒮) :
    ModelsBSigma 2 M 𝒮 ↔ ModelsRT1Infty M 𝒮 :=
  ⟨fun hB2 ↦ ModelsBSigma.modelsRT1Infty hRCA hB2, fun hRT1 ↦ hRT1.modelsBSigma_two hRCA⟩

/-- $\mathsf{RT}^1_{<\infty}$ implies $\mathsf{I}\Sigma^0_1$ over $\mathsf{RCA}_0^*$. -/
theorem ModelsRT1Infty.modelsISigma_one (hRCA : ModelsRCA0Star M 𝒮) (hRT1 : ModelsRT1Infty M 𝒮) :
    ModelsISigma 1 M 𝒮 :=
  ModelsBSigma.modelsISigma_one_of_two hRCA.1 (hRT1.modelsBSigma_two hRCA)

/-- $\mathsf{RT}^1_{<\infty}$ implies $\mathsf{RCA}_0$ over $\mathsf{RCA}_0^*$. -/
theorem ModelsRT1Infty.modelsRCA0 (hRCA : ModelsRCA0Star M 𝒮) (hRT1 : ModelsRT1Infty M 𝒮) :
    ModelsRCA0 M 𝒮 :=
  ⟨hRCA, hRT1.modelsISigma_one hRCA⟩

/-- Positive witness: the full standard model $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ satisfies
$\mathsf{RT}^1_{<\infty}$. -/
theorem modelsRT1Infty_nat_univ : ModelsRT1Infty ℕ Set.univ :=
  ModelsBSigma.modelsRT1Infty modelsRCA0Star_nat_univ (modelsBSigma_nat 2 Set.univ)

/-- Negative witness: the nonstandard $\mathsf{RCA}_0^* + \mathsf{B}\Sigma^0_1$ model
`(ElemCut, ElemCut.Delta1Def)` refutes $\mathsf{RT}^1_{<\infty}$. -/
theorem not_modelsRT1Infty_elemCut : ¬ ModelsRT1Infty ElemCut ElemCut.Delta1Def :=
  fun h ↦ ElemCut.not_modelsISigma_one (h.modelsISigma_one ElemCut.modelsRCA0Star)

end HirstYokoyama

section ACA0ViaInjections

/-- Injective-range principle on $(M, \mathcal{S})$: the range of every coded injection
$f : M \to M$ belongs to $\mathcal{S}$. -/
def ModelsRangeOfInjections (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ∀ f : M → M, IsCodedFun M 𝒮 f → Function.Injective f → Set.range f ∈ 𝒮

/-- Definitional unfolding of `ModelsRangeOfInjections`. -/
theorem modelsRangeOfInjections_def (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsRangeOfInjections M 𝒮 =
      (∀ f : M → M, IsCodedFun M 𝒮 f → Function.Injective f → Set.range f ∈ 𝒮) := rfl

/-- $\Sigma^0_1$-comprehension scheme $\Sigma^0_1\text{-}\mathsf{CA}$ on $(M, \mathcal{S})$. -/
def ModelsSigma1CA (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) : Prop :=
  ∀ {m k : ℕ} (φ : L2Formula (m + 1) k), φ.IsSigma 1 →
    ∀ (v : Fin m → M) (S : Fin k → Set M), (∀ j, S j ∈ 𝒮) →
      {x : M | φ.Holds (Fin.snoc v x) S} ∈ 𝒮

/-- Definitional unfolding of `ModelsSigma1CA`. -/
theorem modelsSigma1CA_def (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) :
    ModelsSigma1CA M 𝒮 = (∀ {m k : ℕ} (φ : L2Formula (m + 1) k), φ.IsSigma 1 →
      ∀ (v : Fin m → M) (S : Fin k → Set M), (∀ j, S j ∈ 𝒮) →
        {x : M | φ.Holds (Fin.snoc v x) S} ∈ 𝒮) := rfl

variable {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}

theorem modelsRangeOfInjections_iff :
    ModelsRangeOfInjections M 𝒮 ↔
      ∀ f : M → M, IsCodedFun M 𝒮 f → Function.Injective f → Set.range f ∈ 𝒮 := Iff.rfl

theorem modelsSigma1CA_iff :
    ModelsSigma1CA M 𝒮 ↔ ∀ {m k : ℕ} (φ : L2Formula (m + 1) k), φ.IsSigma 1 →
      ∀ (v : Fin m → M) (S : Fin k → Set M), (∀ j, S j ∈ 𝒮) →
        {x : M | φ.Holds (Fin.snoc v x) S} ∈ 𝒮 := Iff.rfl

/-- $\mathsf{ACA}_0$ implies the injective-range principle. -/
theorem ModelsACA0.modelsRangeOfInjections (hACA : ModelsACA0 M 𝒮) :
    ModelsRangeOfInjections M 𝒮 := by
  intro f hf _
  let G : Set M := {p : M | ∃ x : M, p = ExpArith.mPair x (f x)}
  let φ : L2Formula 1 1 :=
    ((ExpArith.mPairEqFormula (.var (Fin.last 1).castSucc)
        (.var (Fin.last 0).castSucc.castSucc) (.var (Fin.last 2))).and
      (.mem 0 (.var (Fin.last 2)))).ex.ex
  have hset : Set.range f = {y : M | φ.Holds (Fin.snoc Fin.elim0 y) (fun _ ↦ G)} := by
    ext y
    simp only [Set.mem_range, Set.mem_ofPred_eq, φ, L2Formula.holds_ex, L2Formula.holds_and,
      ExpArith.holds_mPairEqFormula_iff hACA.1.1.1, L2Formula.holds_mem, L2Term.eval_var,
      Fin.snoc_last, Fin.snoc_castSucc, G]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, ExpArith.mPair x (f x), hx ▸ rfl, x, rfl⟩,
      fun ⟨x, _, hmp, _, hx'⟩ ↦
        let ⟨rfl, hfy⟩ := ExpArith.mPair_injective hACA.1.1.1 (hmp.trans hx'); ⟨x, hfy.symm⟩⟩
  rw [hset]
  exact hACA.2 φ Fin.elim0 (fun _ ↦ G) (fun _ ↦ hf)

private theorem two_mul_ne_two_mul_add_one (a b : M) : 2 * a ≠ 2 * b + 1 := by
  intro h
  have h12 : (1 : M) < 2 := by rw [← one_add_one_eq_two]; exact ExpArith.lt_add_one 1
  have h0 : ExpArith.modM (2 * a) 2 = 0 :=
    (ExpArith.divM_eq_and_modM_eq (q := a) (r := 0) (by simp) ExpArith.two_pos).2
  have h1 : ExpArith.modM (2 * b + 1) 2 = 1 :=
    (ExpArith.divM_eq_and_modM_eq (q := b) (r := 1) rfl h12).2
  rw [h, h1] at h0; exact zero_ne_one h0.symm

private theorem mUnpair1_le (hI0 : ModelsISigma 0 M 𝒮) (p : M) : ExpArith.mUnpair1 p ≤ p :=
  (ExpArith.le_mPair_left hI0 _ _).trans_eq (ExpArith.mPair_mUnpair hI0 p)

private theorem mUnpair2_le (hI0 : ModelsISigma 0 M 𝒮) (p : M) : ExpArith.mUnpair2 p ≤ p :=
  (ExpArith.le_mPair_right hI0 _ _).trans_eq (ExpArith.mPair_mUnpair hI0 p)

/-- Over $\mathsf{RCA}_0$, the injective-range principle implies $\Sigma^0_1$-comprehension. -/
theorem ModelsRangeOfInjections.modelsSigma1CA (hRCA : ModelsRCA0 M 𝒮)
    (hRange : ModelsRangeOfInjections M 𝒮) : ModelsSigma1CA M 𝒮 := by
  classical
  intro m k φ hφ v S hS
  obtain ⟨θ, hθ, hiff⟩ := exists_single_ex_of_isSigma1 hRCA.1.1 hφ
  let ρ1 : Fin (m + 2) → Fin (m + 4) :=
    Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (m + 2)).castSucc) (Fin.last (m + 3))
  let ρ2 : Fin (m + 2) → Fin (m + 5) :=
    Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (m + 2)).castSucc.castSucc) (Fin.last (m + 4))
  let isMin : L2Formula (m + 4) k :=
    (θ.renameVars ρ1).and (L2Formula.bdAllLt (.var (Fin.last (m + 3))) (θ.renameVars ρ2).not)
  have hisMin : isMin.IsSigma0 := .and (hθ.renameVars ρ1) (.bdAllLt _ (hθ.renameVars ρ2).not)
  let twoT : ∀ {n}, L2Term n := .add .one .one
  let gr : L2Formula (m + 2) k :=
    L2Formula.bdExLe (.var (Fin.last m).castSucc)
      (L2Formula.bdExLe (.var (Fin.last m).castSucc.castSucc)
        ((ExpArith.mPairEqFormula (.var (Fin.last (m + 2)).castSucc) (.var (Fin.last (m + 3)))
            (.var (Fin.last m).castSucc.castSucc.castSucc)).and
          ((isMin.and (.eq (.var (Fin.last (m + 1)).castSucc.castSucc)
              (.mul twoT (.var (Fin.last (m + 2)).castSucc)))).or
            (isMin.not.and (.eq (.var (Fin.last (m + 1)).castSucc.castSucc)
              (.add (.mul twoT (.var (Fin.last m).castSucc.castSucc.castSucc)) .one))))))
  have hgr : gr.IsSigma0 :=
    .bdExLe _ (.bdExLe _ (.and (ExpArith.isSigma0_mPairEqFormula _ _ _)
      (.or (.and hisMin (.eq _ _)) (.and hisMin.not (.eq _ _)))))
  let P : M → M → Prop := fun x y ↦
    θ.Holds (Fin.snoc (Fin.snoc v x) y) S ∧ ∀ y' < y, ¬ θ.Holds (Fin.snoc (Fin.snoc v x) y') S
  let f : M → M := fun p ↦
    if P (ExpArith.mUnpair1 p) (ExpArith.mUnpair2 p) then 2 * ExpArith.mUnpair1 p else 2 * p + 1
  have hgr_ev : ∀ p z : M, gr.Holds (Fin.snoc (Fin.snoc v p) z) S ↔ f p = z := fun p z ↦ by
    simp only [gr, isMin, twoT, L2Formula.holds_bdExLe, L2Formula.holds_and, L2Formula.holds_or,
      L2Formula.holds_not, L2Formula.holds_eq, L2Formula.holds_bdAllLt,
      ExpArith.holds_mPairEqFormula_iff hRCA.1.1, L2Formula.holds_renameVars, L2Term.eval_var,
      L2Term.eval_add, L2Term.eval_mul, L2Term.eval_one, one_add_one_eq_two, ρ1, ρ2, comp_snoc,
      Function.comp_def, Fin.snoc_last, Fin.snoc_castSucc]
    constructor
    · rintro ⟨x, _, y, _, hmp, hdisj⟩
      have hx : ExpArith.mUnpair1 p = x := by rw [← hmp, ExpArith.mUnpair1_mPair hRCA.1.1]
      have hy : ExpArith.mUnpair2 p = y := by rw [← hmp, ExpArith.mUnpair2_mPair hRCA.1.1]
      simp only [f, hx, hy]
      rcases hdisj with ⟨hP, hz⟩ | ⟨hnP, hz⟩
      · have hPx : P x y := hP; simp [hPx, hz]
      · have hnPx : ¬ P x y := hnP; simp [hnPx, hz]
    · rintro rfl
      refine ⟨ExpArith.mUnpair1 p, mUnpair1_le hRCA.1.1 p,
        ExpArith.mUnpair2 p, mUnpair2_le hRCA.1.1 p, ExpArith.mPair_mUnpair hRCA.1.1 p, ?_⟩
      by_cases hP : P (ExpArith.mUnpair1 p) (ExpArith.mUnpair2 p)
      · exact Or.inl ⟨hP, by simp [f, hP]⟩
      · exact Or.inr ⟨hP, by simp [f, hP]⟩
  have hf_coded : IsCodedFun M 𝒮 f :=
    hRCA.1.isCodedFun_of_delta1 gr gr (.of_isSigma0 hgr) (.of_isSigma0 hgr) v S hS f hgr_ev
      (fun _ _ ↦ Iff.rfl)
  have hf_inj : Function.Injective f := fun p₁ p₂ hEq ↦ by
    simp only [f] at hEq
    split_ifs at hEq with h1 h2 h2
    · have hx : ExpArith.mUnpair1 p₁ = ExpArith.mUnpair1 p₂ :=
        ExpArith.mul_left_cancel_of_pos ExpArith.two_pos hEq
      have hy : ExpArith.mUnpair2 p₁ = ExpArith.mUnpair2 p₂ := by
        rcases lt_trichotomy (ExpArith.mUnpair2 p₁) (ExpArith.mUnpair2 p₂) with hlt | heq | hgt
        · exact absurd (hx ▸ h1.1) (h2.2 _ hlt)
        · exact heq
        · exact absurd (hx.symm ▸ h2.1) (h1.2 _ hgt)
      rw [← ExpArith.mPair_mUnpair hRCA.1.1 p₁, ← ExpArith.mPair_mUnpair hRCA.1.1 p₂, hx, hy]
    · exact absurd hEq (two_mul_ne_two_mul_add_one _ _)
    · exact absurd hEq.symm (two_mul_ne_two_mul_add_one _ _)
    · exact ExpArith.mul_left_cancel_of_pos ExpArith.two_pos (ExpArith.add_right_cancel' hEq)
  let R : Set M := Set.range f
  have hR : R ∈ 𝒮 := hRange f hf_coded hf_inj
  let mem2 : L2Formula 1 1 := .mem 0 (.mul (.add .one .one) (.var (Fin.last 0)))
  have hset : {x : M | φ.Holds (Fin.snoc v x) S} =
      {x : M | mem2.Holds (Fin.snoc Fin.elim0 x) (fun _ ↦ R)} := by
    ext x
    simp only [Set.mem_ofPred_eq, hiff, mem2, L2Formula.holds_mem, L2Term.eval_mul,
      L2Term.eval_add, L2Term.eval_one, L2Term.eval_var, one_add_one_eq_two, Fin.snoc_last, R,
      Set.mem_range]
    constructor
    · intro hex
      obtain ⟨y, hy, hmin⟩ := exists_least_sigma0 hRCA.1.1 θ hθ (Fin.snoc v x) S hS hex
      have hPx : P x y := ⟨hy, hmin⟩
      exact ⟨ExpArith.mPair x y, by
        simp [f, ExpArith.mUnpair1_mPair hRCA.1.1, ExpArith.mUnpair2_mPair hRCA.1.1, hPx]⟩
    · rintro ⟨p, hp⟩
      simp only [f] at hp; split_ifs at hp with hP
      · exact ⟨ExpArith.mUnpair2 p, ExpArith.mul_left_cancel_of_pos ExpArith.two_pos hp ▸ hP.1⟩
      · exact absurd hp.symm (two_mul_ne_two_mul_add_one _ _)
  rw [hset]
  exact hRCA.1.2 mem2 mem2 (.of_isSigma0 (.mem _ _)) (.of_isSigma0 (.mem _ _)) Fin.elim0
    (fun _ ↦ R) (fun _ ↦ hR) (fun _ ↦ Iff.rfl)

private noncomputable def tupleCode : ∀ {m : ℕ}, (Fin m → M) → M
  | 0, _ => 0
  | _ + 1, v => ExpArith.mPair (tupleCode (v ∘ Fin.castSucc)) (v (Fin.last _))

private noncomputable def decodeTuple : ∀ (m : ℕ), M → (Fin m → M)
  | 0, _ => Fin.elim0
  | m + 1, p => Fin.snoc (decodeTuple m (ExpArith.mUnpair1 p)) (ExpArith.mUnpair2 p)

private theorem decodeTuple_tupleCode (hI0 : ModelsISigma 0 M 𝒮) :
    ∀ {m : ℕ} (v : Fin m → M), decodeTuple m (tupleCode v) = v
  | 0, _ => by ext i; exact Fin.elim0 i
  | m + 1, v => by
    simp only [decodeTuple, tupleCode, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0,
      decodeTuple_tupleCode hI0]
    ext j; cases j using Fin.lastCases <;> simp

private theorem decodeTuple_mPair (hI0 : ModelsISigma 0 M 𝒮) (m : ℕ) (p x : M) :
    decodeTuple (m + 1) (ExpArith.mPair p x) = Fin.snoc (decodeTuple m p) x := by
  simp only [decodeTuple, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]

private def decodeMatch : ∀ m : ℕ, L2Formula (m + 1) 0
  | 0 => .top
  | m + 1 =>
    let ρ : Fin (m + 1) → Fin (m + 3) :=
      Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc) (Fin.last (m + 2))
    L2Formula.bdExLe (.var (Fin.last (m + 1)))
      ((ExpArith.mPairEqFormula (.var (Fin.last (m + 2))) (.var (Fin.last m).castSucc.castSucc)
          (.var (Fin.last (m + 1)).castSucc)).and
        ((decodeMatch m).renameVars ρ))

private theorem isSigma0_decodeMatch : ∀ m : ℕ, (decodeMatch m).IsSigma0
  | 0 => .top
  | m + 1 => .bdExLe _ (.and (ExpArith.isSigma0_mPairEqFormula _ _ _)
      ((isSigma0_decodeMatch m).renameVars _))

private theorem holds_decodeMatch_iff (hI0 : ModelsISigma 0 M 𝒮) :
    ∀ (m : ℕ) (v : Fin m → M) (p : M),
      (decodeMatch m).Holds (Fin.snoc v p) Fin.elim0 ↔ decodeTuple m p = v
  | 0, _, _ => by simp only [decodeMatch, L2Formula.holds_top, true_iff]; ext i; exact Fin.elim0 i
  | m + 1, v, p => by
    simp only [decodeMatch, L2Formula.holds_bdExLe, L2Formula.holds_and,
      ExpArith.holds_mPairEqFormula_iff hI0, L2Formula.holds_renameVars, L2Term.eval_var,
      comp_snoc, Function.comp_def, Fin.snoc_last, Fin.snoc_castSucc, holds_decodeMatch_iff hI0 m]
    constructor
    · rintro ⟨a, _, hmp, hdec⟩
      rw [← hmp, decodeTuple_mPair hI0, hdec]
      ext j; cases j using Fin.lastCases <;> simp
    · intro hdec
      refine ⟨ExpArith.mUnpair1 p, mUnpair1_le hI0 p, ?_, ?_⟩
      · have hlast := congrFun hdec (Fin.last m)
        simp only [decodeTuple, Fin.snoc_last] at hlast
        rw [← hlast, ExpArith.mPair_mUnpair hI0]
      · ext i; have hi := congrFun hdec i.castSucc
        simp only [decodeTuple, Fin.snoc_castSucc] at hi; exact hi

private def exMany : ∀ (m : ℕ) {k : ℕ}, L2Formula (m + 1) k → L2Formula 1 k
  | 0, _, φ => φ
  | m + 1, _, φ => exMany m φ.ex

private theorem isSigma1_exMany : ∀ (m : ℕ) {k : ℕ} {φ : L2Formula (m + 1) k},
    φ.IsSigma 1 → (exMany m φ).IsSigma 1
  | 0, _, _, h => h
  | m + 1, _, _, h => isSigma1_exMany m h.ex

private theorem cons_snoc {α : Type*} {m : ℕ} (p : α) (v : Fin m → α) (x : α) :
    Fin.cons (α := fun _ ↦ α) p (Fin.snoc v x) = Fin.snoc (Fin.cons p v) x := by
  ext i; cases i using Fin.lastCases with
  | last => simp
  | cast j => cases j using Fin.cases with
    | zero => simp
    | succ _ => rw [Fin.snoc_castSucc, Fin.cons_succ, Fin.castSucc_succ, Fin.cons_succ,
        Fin.snoc_castSucc]

private theorem holds_exMany_iff : ∀ (m : ℕ) {k : ℕ} (φ : L2Formula (m + 1) k) (p : M)
    (S : Fin k → Set M),
    (exMany m φ).Holds (Fin.snoc Fin.elim0 p) S ↔ ∃ v : Fin m → M, φ.Holds (Fin.cons p v) S
  | 0, _, φ, p, S => by
    have h0 (v : Fin 0 → M) : Fin.cons (α := fun _ ↦ M) p v = Fin.snoc Fin.elim0 p := by
      ext i; fin_cases i; rfl
    exact ⟨fun h ↦ ⟨Fin.elim0, (h0 Fin.elim0).symm ▸ h⟩, fun ⟨v, hv⟩ ↦ h0 v ▸ hv⟩
  | m + 1, _, φ, p, S => by
    simp only [exMany, holds_exMany_iff m, L2Formula.holds_ex]
    exact ⟨fun ⟨v, x, h⟩ ↦ ⟨Fin.snoc v x, (cons_snoc p v x).symm ▸ h⟩,
      fun ⟨v, h⟩ ↦ ⟨v ∘ Fin.castSucc, v (Fin.last m), by
        rw [← cons_snoc]; convert h using 2; ext j; cases j using Fin.lastCases <;> simp⟩⟩

private theorem tupleSet_mem_of_isSigma0 (hI0 : ModelsISigma 0 M 𝒮) (hS1 : ModelsSigma1CA M 𝒮)
    {m k : ℕ} (φ : L2Formula m k) (hφ : φ.IsSigma0) (S : Fin k → Set M) (hS : ∀ j, S j ∈ 𝒮) :
    {p : M | φ.Holds (decodeTuple m p) S} ∈ 𝒮 := by
  let ρm : Fin (m + 1) → Fin (m + 1) := Fin.snoc (fun i ↦ Fin.succ i) 0
  let ρf : Fin m → Fin (m + 1) := fun i ↦ Fin.succ i
  let body : L2Formula (m + 1) k :=
    (((decodeMatch m).mapParams Fin.elim0).renameVars ρm).and (φ.renameVars ρf)
  have hbody : body.IsSigma 1 := .of_isSigma0 (.and
    (((isSigma0_decodeMatch m).mapParams _).renameVars ρm) (hφ.renameVars ρf))
  have hset : {p : M | φ.Holds (decodeTuple m p) S} =
      {p : M | (exMany m body).Holds (Fin.snoc Fin.elim0 p) S} := by
    ext p
    have hS0 : (fun j : Fin 0 ↦ S j.elim0) = Fin.elim0 := by ext j; exact Fin.elim0 j
    simp only [Set.mem_ofPred_eq, holds_exMany_iff, body, L2Formula.holds_and,
      L2Formula.holds_renameVars, L2Formula.holds_mapParams, ρm, ρf, comp_snoc, Function.comp_def,
      Fin.cons_zero, Fin.cons_succ, hS0, holds_decodeMatch_iff hI0]
    exact ⟨fun h ↦ ⟨decodeTuple m p, rfl, h⟩, fun ⟨_, hv, h⟩ ↦ hv ▸ h⟩
  rw [hset]
  exact hS1 (exMany m body) (isSigma1_exMany m hbody) Fin.elim0 S hS

private theorem tupleSet_mem_of_sigma1CA (hI0 : ModelsISigma 0 M 𝒮) (hS1 : ModelsSigma1CA M 𝒮) :
    ∀ {m k : ℕ} (φ : L2Formula m k) (S : Fin k → Set M), (∀ j, S j ∈ 𝒮) →
      {p : M | φ.Holds (decodeTuple m p) S} ∈ 𝒮 := by
  intro m k φ
  induction φ with
  | falsum => exact tupleSet_mem_of_isSigma0 hI0 hS1 .falsum .falsum
  | eq t₁ t₂ => exact tupleSet_mem_of_isSigma0 hI0 hS1 (.eq t₁ t₂) (.eq t₁ t₂)
  | le t₁ t₂ => exact tupleSet_mem_of_isSigma0 hI0 hS1 (.le t₁ t₂) (.le t₁ t₂)
  | mem j t => exact tupleSet_mem_of_isSigma0 hI0 hS1 (.mem j t) (.mem j t)
  | imp φ ψ ihφ ihψ =>
    intro S hS
    let Xφ := {p : M | φ.Holds (decodeTuple _ p) S}
    let Xψ := {p : M | ψ.Holds (decodeTuple _ p) S}
    let γ : L2Formula 1 2 := .imp (.mem 0 (.var (Fin.last 0))) (.mem 1 (.var (Fin.last 0)))
    have hset : {p : M | (φ.imp ψ).Holds (decodeTuple _ p) S} =
        {p : M | γ.Holds (Fin.snoc Fin.elim0 p) ![Xφ, Xψ]} := by
      ext p
      simp only [Set.mem_ofPred_eq, L2Formula.holds_imp, γ, L2Formula.holds_mem, L2Term.eval_var,
        Fin.snoc_last, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Xφ, Xψ]
    rw [hset]
    refine hS1 γ (.of_isSigma0 (.imp (.mem _ _) (.mem _ _))) Fin.elim0 ![Xφ, Xψ] fun j ↦ ?_
    fin_cases j <;> [exact ihφ S hS; exact ihψ S hS]
  | @all m k φ ih =>
    intro S hS
    let Xφ := {q : M | φ.Holds (decodeTuple (m + 1) q) S}
    let exNot : L2Formula 1 1 :=
      ((ExpArith.mPairEqFormula (.var (Fin.last 0).castSucc.castSucc)
          (.var (Fin.last 1).castSucc) (.var (Fin.last 2))).and
        (.not (.mem 0 (.var (Fin.last 2))))).ex.ex
    let Y := {p : M | exNot.Holds (Fin.snoc Fin.elim0 p) (fun _ ↦ Xφ)}
    have hY : Y ∈ 𝒮 := hS1 exNot
      (L2Formula.IsSigma.ex_isSigma0 (.and (ExpArith.isSigma0_mPairEqFormula _ _ _)
        (.not (.mem _ _)))).ex Fin.elim0 (fun _ ↦ Xφ) (fun _ ↦ ih S hS)
    let negY : L2Formula 1 1 := .not (.mem 0 (.var (Fin.last 0)))
    have hset : {p : M | φ.all.Holds (decodeTuple m p) S} =
        {p : M | negY.Holds (Fin.snoc Fin.elim0 p) (fun _ ↦ Y)} := by
      ext p
      simp only [Set.mem_ofPred_eq, L2Formula.holds_all, negY, L2Formula.holds_not,
        L2Formula.holds_mem, L2Term.eval_var, Fin.snoc_last, Y, exNot, L2Formula.holds_ex,
        L2Formula.holds_and, ExpArith.holds_mPairEqFormula_iff hI0, Fin.snoc_castSucc, Xφ]
      exact ⟨fun hall ⟨x, _, hmp, hnq⟩ ↦ hnq (by rw [← hmp, decodeTuple_mPair hI0]; exact hall x),
        fun hno x ↦ by
          by_contra hnf; exact hno ⟨x, ExpArith.mPair p x, rfl, by rwa [decodeTuple_mPair hI0]⟩⟩
    rw [hset]
    exact hS1 negY (.of_isSigma0 (.not (.mem _ _))) Fin.elim0 (fun _ ↦ Y) (fun _ ↦ hY)

/-- Over $\mathsf{RCA}_0$, the subsystems $\mathsf{ACA}_0$, $\Sigma^0_1$-$\mathsf{CA}$, and the
injective-range principle are mutually equivalent. -/
theorem modelsACA0_tfae (hRCA : ModelsRCA0 M 𝒮) :
    List.TFAE [ModelsACA0 M 𝒮, ModelsSigma1CA M 𝒮, ModelsRangeOfInjections M 𝒮] := by
  tfae_have 1 → 3 := fun hACA ↦ hACA.modelsRangeOfInjections
  tfae_have 3 → 2 := fun hRange ↦ hRange.modelsSigma1CA hRCA
  tfae_have 2 → 1 := fun hS1 ↦ ⟨hRCA, fun {m k} φ v S hS ↦ by
    let Xφ := {q : M | φ.Holds (decodeTuple (m + 1) q) S}
    let γ : L2Formula 2 1 :=
      ((ExpArith.mPairEqFormula (.var (Fin.last 0).castSucc.castSucc)
          (.var (Fin.last 1).castSucc) (.var (Fin.last 2))).and
        (.mem 0 (.var (Fin.last 2)))).ex
    have hset : {x : M | φ.Holds (Fin.snoc v x) S} =
        {x : M | γ.Holds (Fin.snoc (fun _ : Fin 1 ↦ tupleCode v) x) (fun _ ↦ Xφ)} := by
      ext x
      simp only [Set.mem_ofPred_eq, γ, L2Formula.holds_ex, L2Formula.holds_and,
        ExpArith.holds_mPairEqFormula_iff hRCA.1.1, L2Formula.holds_mem, L2Term.eval_var,
        Fin.snoc_last, Fin.snoc_castSucc, Xφ]
      exact ⟨fun hx ↦ ⟨ExpArith.mPair (tupleCode v) x, rfl, by
          rwa [decodeTuple_mPair hRCA.1.1, decodeTuple_tupleCode hRCA.1.1]⟩,
        fun ⟨_, hmp, hq⟩ ↦ by
          rwa [← hmp, decodeTuple_mPair hRCA.1.1, decodeTuple_tupleCode hRCA.1.1] at hq⟩
    rw [hset]
    exact hS1 γ (.ex_isSigma0 (.and (ExpArith.isSigma0_mPairEqFormula _ _ _) (.mem _ _)))
      (fun _ ↦ tupleCode v) (fun _ ↦ Xφ) (fun _ ↦ tupleSet_mem_of_sigma1CA hRCA.1.1 hS1 φ S hS)⟩
  tfae_finish

/-- Equivalence $\mathsf{ACA}_0 \leftrightarrow \text{injective-range principle}$ over
$\mathsf{RCA}_0$. -/
theorem modelsACA0_iff_modelsRangeOfInjections (hRCA : ModelsRCA0 M 𝒮) :
    ModelsACA0 M 𝒮 ↔ ModelsRangeOfInjections M 𝒮 :=
  (modelsACA0_tfae hRCA).out 1 3

/-- Positive witness: the full standard model $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ satisfies
the injective-range principle. -/
theorem modelsRangeOfInjections_nat_univ : ModelsRangeOfInjections ℕ Set.univ :=
  modelsACA0_nat_univ.modelsRangeOfInjections

/-- Negative witness: the singleton family containing only the Cantor-pair graph of
$x \mapsto x + 1$ fails the injective-range principle on $\mathbb{N}$. -/
theorem not_modelsRangeOfInjections_nat_singleton_succGraph :
    ¬ ModelsRangeOfInjections ℕ {{p : ℕ | ∃ x : ℕ, p = ExpArith.mPair x (x + 1)}} := by
  intro hRange
  have heq : Set.range (fun x : ℕ ↦ x + 1) = {p : ℕ | ∃ x : ℕ, p = ExpArith.mPair x (x + 1)} :=
    Set.mem_singleton_iff.mp (hRange (fun x : ℕ ↦ x + 1) (Set.mem_singleton _) Nat.succ_injective)
  obtain ⟨x, hx⟩ : (1 : ℕ) ∈ {p : ℕ | ∃ x : ℕ, p = ExpArith.mPair x (x + 1)} := heq ▸ ⟨0, rfl⟩
  have h2 := (ExpArith.mPair_eq_iff (modelsISigma_nat 0 ∅)).mp hx.symm
  have hmul : 1 * 2 ≤ (x + (x + 1)) * (x + (x + 1) + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

end ACA0ViaInjections

section KonigsLemmaInACA0

/-- A number $p = \langle \ell, c \rangle \in M$ codes a finite $r$-ary sequence of length $\ell$
with base-$2^K$ entry width when $c < 2^{K \ell}$ and every coordinate $< \ell$ is $< r$. -/
def IsCodedSeqM {M : Type*} [ExpArith M] (r K p : M) : Prop :=
  ExpArith.mUnpair2 p < ExpArith.exp2 (K * ExpArith.mUnpair1 p) ∧
    ∀ i < ExpArith.mUnpair1 p, ExpArith.seqAt K (ExpArith.mUnpair2 p) i < r

/-- Definitional unfolding of `IsCodedSeqM`. -/
theorem isCodedSeqM_def {M : Type*} [ExpArith M] (r K p : M) :
    IsCodedSeqM r K p = (ExpArith.mUnpair2 p < ExpArith.exp2 (K * ExpArith.mUnpair1 p) ∧
      ∀ i < ExpArith.mUnpair1 p, ExpArith.seqAt K (ExpArith.mUnpair2 p) i < r) := rfl

/-- Coded prefix relation: $p_1$ is a prefix of $p_2$ in base-$2^K$ sequence coding. -/
def IsSeqPrefixM {M : Type*} [ExpArith M] (K p₁ p₂ : M) : Prop :=
  ExpArith.mUnpair1 p₁ ≤ ExpArith.mUnpair1 p₂ ∧
    ∀ i < ExpArith.mUnpair1 p₁,
      ExpArith.seqAt K (ExpArith.mUnpair2 p₁) i = ExpArith.seqAt K (ExpArith.mUnpair2 p₂) i

/-- Definitional unfolding of `IsSeqPrefixM`. -/
theorem isSeqPrefixM_def {M : Type*} [ExpArith M] (K p₁ p₂ : M) :
    IsSeqPrefixM K p₁ p₂ = (ExpArith.mUnpair1 p₁ ≤ ExpArith.mUnpair1 p₂ ∧
      ∀ i < ExpArith.mUnpair1 p₁,
        ExpArith.seqAt K (ExpArith.mUnpair2 p₁) i = ExpArith.seqAt K (ExpArith.mUnpair2 p₂) i) :=
  rfl

/-- An infinite prefix-closed coded $r$-ary tree $T \in \mathcal{S}$ with base-$2^K$ entry width.
-/
def IsInfPrefixClosedTreeM (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) (r K : M) (T : Set M) :
    Prop :=
  T ∈ 𝒮 ∧ (∀ p ∈ T, IsCodedSeqM r K p) ∧
    (∀ p₁ p₂ : M, IsCodedSeqM r K p₁ → p₂ ∈ T → IsSeqPrefixM K p₁ p₂ → p₁ ∈ T) ∧
    (∀ n : M, ∃ p ∈ T, n ≤ ExpArith.mUnpair1 p)

/-- Definitional unfolding of `IsInfPrefixClosedTreeM`. -/
theorem isInfPrefixClosedTreeM_def (M : Type*) [ExpArith M] (𝒮 : Set (Set M)) (r K : M)
    (T : Set M) :
    IsInfPrefixClosedTreeM M 𝒮 r K T = (T ∈ 𝒮 ∧ (∀ p ∈ T, IsCodedSeqM r K p) ∧
      (∀ p₁ p₂ : M, IsCodedSeqM r K p₁ → p₂ ∈ T → IsSeqPrefixM K p₁ p₂ → p₁ ∈ T) ∧
      (∀ n : M, ∃ p ∈ T, n ≤ ExpArith.mUnpair1 p)) := rfl

variable {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}

@[simp, grind =] theorem isCodedSeqM_iff {r K p : M} :
    IsCodedSeqM r K p ↔ ExpArith.mUnpair2 p < ExpArith.exp2 (K * ExpArith.mUnpair1 p) ∧
      ∀ i < ExpArith.mUnpair1 p, ExpArith.seqAt K (ExpArith.mUnpair2 p) i < r := Iff.rfl

@[simp, grind =] theorem isSeqPrefixM_iff {K p₁ p₂ : M} :
    IsSeqPrefixM K p₁ p₂ ↔ ExpArith.mUnpair1 p₁ ≤ ExpArith.mUnpair1 p₂ ∧
      ∀ i < ExpArith.mUnpair1 p₁,
        ExpArith.seqAt K (ExpArith.mUnpair2 p₁) i = ExpArith.seqAt K (ExpArith.mUnpair2 p₂) i :=
  Iff.rfl

@[simp, grind =] theorem isInfPrefixClosedTreeM_iff {r K : M} {T : Set M} :
    IsInfPrefixClosedTreeM M 𝒮 r K T ↔ T ∈ 𝒮 ∧ (∀ p ∈ T, IsCodedSeqM r K p) ∧
      (∀ p₁ p₂ : M, IsCodedSeqM r K p₁ → p₂ ∈ T → IsSeqPrefixM K p₁ p₂ → p₁ ∈ T) ∧
      (∀ n : M, ∃ p ∈ T, n ≤ ExpArith.mUnpair1 p) := Iff.rfl

private theorem modelsInduction_of_aca0 (hACA : ModelsACA0 M 𝒮) :
    ModelsInduction M 𝒮 (fun {_ _} _ ↦ True) := by
  intro m k φ _ v S hS h0 hstep x
  let X : Set M := {y : M | φ.Holds (Fin.snoc v y) S}
  have hmem : ∀ y : M, (L2Formula.mem (0 : Fin 1) (.var (Fin.last 0))).Holds
      (Fin.snoc Fin.elim0 y) (fun _ ↦ X) ↔ φ.Holds (Fin.snoc v y) S := fun y ↦ by
    simp only [L2Formula.holds_mem, L2Term.eval_var, Fin.snoc_last, X, Set.mem_ofPred_eq]
  exact (hmem x).mp (hACA.1.1.1 (.mem (0 : Fin 1) (.var (Fin.last 0))) (.mem _ _) Fin.elim0
    (fun _ ↦ X) (fun _ ↦ hACA.2 φ v S hS) ((hmem 0).mpr h0)
    (fun y hy ↦ (hmem (y + 1)).mpr (hstep y ((hmem y).mp hy))) x)

/-- Every model of $\mathsf{ACA}_0$ satisfies $\mathsf{I}\Sigma^0_n$ for all $n \in \mathbb{N}$. -/
theorem ModelsACA0.modelsISigma (hACA : ModelsACA0 M 𝒮) (n : ℕ) : ModelsISigma n M 𝒮 :=
  fun φ _ ↦ modelsInduction_of_aca0 hACA φ trivial

private theorem seqAt_modM_exp2 (hI0 : ModelsISigma 0 M 𝒮) {K c i j : M} (hj : j < i) :
    ExpArith.seqAt K (ExpArith.modM c (ExpArith.exp2 (K * i))) j = ExpArith.seqAt K c j := by
  obtain ⟨d, hd⟩ := exists_add_of_le (ExpArith.add_one_le_iff.mpr hj)
  set r := ExpArith.modM c (ExpArith.exp2 (K * i)); set Q := ExpArith.divM c (ExpArith.exp2 (K * i))
  have hcQ : ExpArith.exp2 (K * i) * Q + r = c :=
    ExpArith.mul_divM_add_modM hI0 (a := c) (ExpArith.exp2_pos (K * i))
  set qr := ExpArith.divM r (ExpArith.exp2 (K * j))
  set rr := ExpArith.modM r (ExpArith.exp2 (K * j))
  have hrq : ExpArith.exp2 (K * j) * qr + rr = r :=
    ExpArith.mul_divM_add_modM hI0 (a := r) (ExpArith.exp2_pos (K * j))
  have hKi : ExpArith.exp2 (K * i) =
      ExpArith.exp2 (K * j) * (ExpArith.exp2 K * ExpArith.exp2 (K * d)) := by
    rw [← ExpArith.exp2_add, ← ExpArith.exp2_add, hd]; congr 1; ring
  have hdiv_c : ExpArith.divM c (ExpArith.exp2 (K * j)) =
      ExpArith.exp2 K * (ExpArith.exp2 (K * d) * Q) + qr :=
    (ExpArith.divM_eq_and_modM_eq (r := rr) (by rw [← hcQ, hKi, ← hrq]; ring)
      (ExpArith.modM_lt hI0 (a := r) (ExpArith.exp2_pos (K * j)))).1
  set q2 := ExpArith.divM qr (ExpArith.exp2 K); set r2 := ExpArith.modM qr (ExpArith.exp2 K)
  have hqr2 : ExpArith.exp2 K * q2 + r2 = qr :=
    ExpArith.mul_divM_add_modM hI0 (a := qr) (ExpArith.exp2_pos K)
  rw [ExpArith.seqAt_def, ExpArith.seqAt_def, hdiv_c]
  exact (ExpArith.divM_eq_and_modM_eq (q := ExpArith.exp2 (K * d) * Q + q2) (r := r2)
    (by rw [← hqr2]; ring) (ExpArith.modM_lt hI0 (ExpArith.exp2_pos K))).2.symm

private theorem modM_exp2_succ (hI0 : ModelsISigma 0 M 𝒮) (K c i : M) :
    ExpArith.modM c (ExpArith.exp2 (K * (i + 1))) =
      ExpArith.modM c (ExpArith.exp2 (K * i)) + ExpArith.exp2 (K * i) * ExpArith.seqAt K c i := by
  set c1 := ExpArith.modM c (ExpArith.exp2 (K * (i + 1)))
  set Q := ExpArith.divM c (ExpArith.exp2 (K * (i + 1)))
  have hcQ : ExpArith.exp2 (K * (i + 1)) * Q + c1 = c :=
    ExpArith.mul_divM_add_modM hI0 (a := c) (ExpArith.exp2_pos (K * (i + 1)))
  set q := ExpArith.divM c1 (ExpArith.exp2 (K * i))
  set r := ExpArith.modM c1 (ExpArith.exp2 (K * i))
  have hc1_eq : ExpArith.exp2 (K * i) * q + r = c1 :=
    ExpArith.mul_divM_add_modM hI0 (a := c1) (ExpArith.exp2_pos (K * i))
  have hK1 : ExpArith.exp2 (K * (i + 1)) = ExpArith.exp2 (K * i) * ExpArith.exp2 K := by
    rw [mul_add, mul_one, ExpArith.exp2_add]
  have hq_lt : q < ExpArith.exp2 K := by
    by_contra hge
    exact not_lt_of_ge (le_trans (le_trans (hK1 ▸ mul_le_mul_of_nonneg_left (not_lt.mp hge) zero_le)
      le_self_add) hc1_eq.le) (ExpArith.modM_lt hI0 (a := c) (ExpArith.exp2_pos (K * (i + 1))))
  have hdm := ExpArith.divM_eq_and_modM_eq (a := c) (b := ExpArith.exp2 (K * i))
    (q := ExpArith.exp2 K * Q + q) (r := r) (by rw [← hcQ, hK1, ← hc1_eq]; ring)
    (ExpArith.modM_lt hI0 (a := c1) (ExpArith.exp2_pos (K * i)))
  have hseq : ExpArith.seqAt K c i = q := by
    rw [ExpArith.seqAt_def, hdm.1]
    exact (ExpArith.divM_eq_and_modM_eq (q := Q) (r := q) rfl hq_lt).2
  rw [hdm.2, hseq, ← hc1_eq, add_comm]

private theorem modM_exp2_append (hI0 : ModelsISigma 0 M 𝒮) {K n c d i : M} (hi : i ≤ n) :
    ExpArith.modM (c + ExpArith.exp2 (K * n) * d) (ExpArith.exp2 (K * i)) =
      ExpArith.modM c (ExpArith.exp2 (K * i)) := by
  obtain ⟨e, rfl⟩ := exists_add_of_le hi
  set q := ExpArith.divM c (ExpArith.exp2 (K * i)); set r := ExpArith.modM c (ExpArith.exp2 (K * i))
  have hcq : ExpArith.exp2 (K * i) * q + r = c :=
    ExpArith.mul_divM_add_modM hI0 (a := c) (ExpArith.exp2_pos (K * i))
  refine (ExpArith.divM_eq_and_modM_eq (q := q + ExpArith.exp2 (K * e) * d) (r := r) ?_
    (ExpArith.modM_lt hI0 (ExpArith.exp2_pos _))).2
  rw [mul_add, ExpArith.exp2_add, ← hcq]; ring

private def modMEqFormula {m k : ℕ} (ta tb tr : L2Term m) : L2Formula m k :=
  (L2Formula.lt tr tb).and
    (L2Formula.bdExLe ta (.eq ta.lift (.add (.mul tb.lift (.var (Fin.last m))) tr.lift)))

private theorem holds_modMEqFormula_iff (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ}
    (ta tb tr : L2Term m) (v : Fin m → M) (S : Fin k → Set M) (hb : 0 < tb.eval v) :
    (modMEqFormula ta tb tr).Holds v S ↔ ExpArith.modM (ta.eval v) (tb.eval v) = tr.eval v := by
  simp only [modMEqFormula, L2Formula.holds_and, L2Formula.holds_lt, L2Formula.holds_bdExLe,
    L2Formula.holds_eq, L2Term.eval_add, L2Term.eval_mul, L2Term.eval_var, L2Term.eval_lift,
    Fin.snoc_last]
  exact ⟨fun ⟨hr, _, _, heq⟩ ↦ (ExpArith.divM_eq_and_modM_eq heq hr).2,
    fun hm ↦ ⟨hm ▸ ExpArith.modM_lt hI0 hb, ExpArith.divM (ta.eval v) (tb.eval v),
      ExpArith.divM_le hI0 hb, hm ▸ (ExpArith.mul_divM_add_modM hI0 hb).symm⟩⟩

private theorem modM_exp2_eq_of_seqAt_eq (hI0 : ModelsISigma 0 M 𝒮) {K c₁ c₂ n : M}
    (h : ∀ j < n, ExpArith.seqAt K c₁ j = ExpArith.seqAt K c₂ j) :
    ExpArith.modM c₁ (ExpArith.exp2 (K * n)) = ExpArith.modM c₂ (ExpArith.exp2 (K * n)) := by
  let tK : L2Term 5 := .var (Fin.last 0).castSucc.castSucc.castSucc.castSucc
  let tc1 : L2Term 5 := .var (Fin.last 1).castSucc.castSucc.castSucc
  let tc2 : L2Term 5 := .var (Fin.last 2).castSucc.castSucc
  let tn : L2Term 5 := .var (Fin.last 3).castSucc
  let tt : L2Term 5 := .var (Fin.last 4)
  let φ : L2Formula 5 0 := .imp (.le tt tn) (L2Formula.bdExLt (.exp2 (.mul tK tt))
    ((modMEqFormula tc1.lift (.exp2 (.mul tK.lift tt.lift)) (.var (Fin.last 5))).and
      (modMEqFormula tc2.lift (.exp2 (.mul tK.lift tt.lift)) (.var (Fin.last 5)))))
  have hφ : φ.IsSigma 0 := L2Formula.IsSigma0.imp (.le _ _) (.bdExLt _
    (.and (.and (.lt _ _) (.bdExLe _ (.eq _ _))) (.and (.lt _ _) (.bdExLe _ (.eq _ _)))))
  let v0 : Fin 4 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K) c₁) c₂) n
  have hev : ∀ t : M, φ.Holds (Fin.snoc v0 t) Fin.elim0 ↔
      (t ≤ n → ExpArith.modM c₁ (ExpArith.exp2 (K * t)) =
        ExpArith.modM c₂ (ExpArith.exp2 (K * t))) := fun t ↦ by
    simp only [φ, tK, tc1, tc2, tn, tt, L2Formula.holds_imp, L2Formula.holds_le,
      L2Formula.holds_bdExLt, L2Formula.holds_and, L2Term.eval_var, L2Term.eval_exp2,
      L2Term.eval_mul, v0, Fin.snoc_last, Fin.snoc_castSucc]
    refine imp_congr_right fun _ ↦ ?_
    have hpos (r : M) :
        0 < (L2Term.exp2 (.mul tK.lift tt.lift)).eval (Fin.snoc (Fin.snoc v0 t) r) :=
      ExpArith.exp2_pos _
    have hm1 (r : M) : (modMEqFormula tc1.lift (.exp2 (.mul tK.lift tt.lift))
        (.var (Fin.last 5))).Holds (Fin.snoc (Fin.snoc v0 t) r) Fin.elim0 ↔
        ExpArith.modM c₁ (ExpArith.exp2 (K * t)) = r := by
      rw [holds_modMEqFormula_iff hI0 _ _ _ _ _ (hpos r)]
      simp only [tK, tc1, tt, L2Term.eval_lift, L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_mul,
        v0, Fin.snoc_last, Fin.snoc_castSucc]
    have hm2 (r : M) : (modMEqFormula tc2.lift (.exp2 (.mul tK.lift tt.lift))
        (.var (Fin.last 5))).Holds (Fin.snoc (Fin.snoc v0 t) r) Fin.elim0 ↔
        ExpArith.modM c₂ (ExpArith.exp2 (K * t)) = r := by
      rw [holds_modMEqFormula_iff hI0 _ _ _ _ _ (hpos r)]
      simp only [tK, tc2, tt, L2Term.eval_lift, L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_mul,
        v0, Fin.snoc_last, Fin.snoc_castSucc]
    exact ⟨fun ⟨r, _, h1, h2⟩ ↦ ((hm1 r).mp h1).trans ((hm2 r).mp h2).symm, fun heq ↦
      ⟨_, ExpArith.modM_lt hI0 (ExpArith.exp2_pos _), (hm1 _).mpr rfl, (hm2 _).mpr heq.symm⟩⟩
  have hbase : φ.Holds (Fin.snoc v0 0) Fin.elim0 := (hev 0).mpr fun _ ↦ by
    rw [mul_zero, ExpArith.exp2_zero,
      (ExpArith.divM_eq_and_modM_eq (q := c₁) (r := 0) (by simp) zero_lt_one).2,
      (ExpArith.divM_eq_and_modM_eq (q := c₂) (r := 0) (by simp) zero_lt_one).2]
  have hstep : ∀ t : M, φ.Holds (Fin.snoc v0 t) Fin.elim0 →
      φ.Holds (Fin.snoc v0 (t + 1)) Fin.elim0 := fun t ht ↦ (hev (t + 1)).mpr fun ht1 ↦ by
    have htn := ExpArith.add_one_le_iff.mp ht1
    rw [modM_exp2_succ hI0, modM_exp2_succ hI0, (hev t).mp ht (le_of_lt htn), h t htn]
  exact (hev n).mp (hI0 φ hφ v0 Fin.elim0 (fun j ↦ Fin.elim0 j) hbase hstep n) le_rfl

private def isCodedSeqFormula {m k : ℕ} (tr tK tp : L2Term m) : L2Formula m k :=
  L2Formula.bdExLe tp (L2Formula.bdExLe tp.lift
    ((ExpArith.mPairEqFormula (.var (Fin.last m).castSucc) (.var (Fin.last (m + 1)))
        tp.lift.lift).and
      ((L2Formula.lt (.var (Fin.last (m + 1)))
          (.exp2 (.mul tK.lift.lift (.var (Fin.last m).castSucc)))).and
        (L2Formula.bdAllLt (.var (Fin.last m).castSucc)
          (L2Formula.bdExLt tr.lift.lift.lift
            (ExpArith.seqAtEqFormula tK.lift.lift.lift.lift
              (.var (Fin.last (m + 1)).castSucc.castSucc)
              (.var (Fin.last (m + 2)).castSucc) (.var (Fin.last (m + 3)))))))))

private theorem holds_isCodedSeqFormula_iff (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ}
    (tr tK tp : L2Term m) (v : Fin m → M) (S : Fin k → Set M) :
    (isCodedSeqFormula tr tK tp).Holds v S ↔ IsCodedSeqM (tr.eval v) (tK.eval v) (tp.eval v) := by
  simp only [isCodedSeqFormula, L2Formula.holds_bdExLe, L2Formula.holds_and, L2Formula.holds_lt,
    L2Formula.holds_bdAllLt, L2Formula.holds_bdExLt, ExpArith.holds_mPairEqFormula_iff hI0,
    ExpArith.holds_seqAtEqFormula_iff hI0, L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_mul,
    L2Term.eval_lift, Fin.snoc_last, Fin.snoc_castSucc, isCodedSeqM_iff]
  exact ⟨fun ⟨ℓ, _, c, _, hmp, hclt, hall⟩ ↦ by
      rw [← hmp, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]
      exact ⟨hclt, fun i hi ↦ let ⟨_, hy, hseq⟩ := hall i hi; hseq ▸ hy⟩,
    fun ⟨hclt, hall⟩ ↦ ⟨ExpArith.mUnpair1 (tp.eval v), mUnpair1_le hI0 _,
      ExpArith.mUnpair2 (tp.eval v), mUnpair2_le hI0 _, ExpArith.mPair_mUnpair hI0 _,
      hclt, fun i hi ↦ ⟨ExpArith.seqAt (tK.eval v) _ i, hall i hi, rfl⟩⟩⟩

private def isSeqPrefixFormula {m k : ℕ} (tK tp₁ tp₂ : L2Term m) : L2Formula m k :=
  L2Formula.bdExLe tp₁ (L2Formula.bdExLe tp₁.lift (L2Formula.bdExLe tp₂.lift.lift
    (L2Formula.bdExLe tp₂.lift.lift.lift
      ((ExpArith.mPairEqFormula (.var (Fin.last m).castSucc.castSucc.castSucc)
          (.var (Fin.last (m + 1)).castSucc.castSucc) tp₁.lift.lift.lift.lift).and
        ((ExpArith.mPairEqFormula (.var (Fin.last (m + 2)).castSucc) (.var (Fin.last (m + 3)))
            tp₂.lift.lift.lift.lift).and
          ((L2Formula.le (.var (Fin.last m).castSucc.castSucc.castSucc)
              (.var (Fin.last (m + 2)).castSucc)).and
            (L2Formula.bdAllLt (.var (Fin.last m).castSucc.castSucc.castSucc)
              (L2Formula.bdExLt (.exp2 tK.lift.lift.lift.lift.lift)
                ((ExpArith.seqAtEqFormula tK.lift.lift.lift.lift.lift.lift
                    (.var (Fin.last (m + 1)).castSucc.castSucc.castSucc.castSucc)
                    (.var (Fin.last (m + 4)).castSucc) (.var (Fin.last (m + 5)))).and
                  (ExpArith.seqAtEqFormula tK.lift.lift.lift.lift.lift.lift
                    (.var (Fin.last (m + 3)).castSucc.castSucc)
                    (.var (Fin.last (m + 4)).castSucc) (.var (Fin.last (m + 5)))))))))))))

private theorem holds_isSeqPrefixFormula_iff (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ}
    (tK tp₁ tp₂ : L2Term m) (v : Fin m → M) (S : Fin k → Set M) :
    (isSeqPrefixFormula tK tp₁ tp₂).Holds v S ↔
      IsSeqPrefixM (tK.eval v) (tp₁.eval v) (tp₂.eval v) := by
  simp only [isSeqPrefixFormula, L2Formula.holds_bdExLe, L2Formula.holds_and, L2Formula.holds_le,
    L2Formula.holds_bdAllLt, L2Formula.holds_bdExLt, ExpArith.holds_mPairEqFormula_iff hI0,
    ExpArith.holds_seqAtEqFormula_iff hI0, L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_lift,
    Fin.snoc_last, Fin.snoc_castSucc, isSeqPrefixM_iff]
  exact ⟨fun ⟨_, _, _, _, _, _, _, _, h1, h2, hle, hall⟩ ↦ by
      rw [← h1, ← h2, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair1_mPair hI0,
        ExpArith.mUnpair2_mPair hI0, ExpArith.mUnpair2_mPair hI0]
      exact ⟨hle, fun i hi ↦ let ⟨_, _, hy1, hy2⟩ := hall i hi; hy1.trans hy2.symm⟩,
    fun ⟨hle, hall⟩ ↦ ⟨ExpArith.mUnpair1 (tp₁.eval v), mUnpair1_le hI0 _,
      ExpArith.mUnpair2 (tp₁.eval v), mUnpair2_le hI0 _,
      ExpArith.mUnpair1 (tp₂.eval v), mUnpair1_le hI0 _,
      ExpArith.mUnpair2 (tp₂.eval v), mUnpair2_le hI0 _,
      ExpArith.mPair_mUnpair hI0 _, ExpArith.mPair_mUnpair hI0 _, hle,
      fun i hi ↦ ⟨ExpArith.seqAt (tK.eval v) _ i, ExpArith.seqAt_lt hI0 _ _ _, rfl,
        (hall i hi).symm⟩⟩⟩

private theorem exists_ext_infNode (hACA : ModelsACA0 M 𝒮) {r K : M} {A InfNode : Set M}
    (hA_mem : A ∈ 𝒮) (hA_seq : ∀ p ∈ A, IsCodedSeqM r K p)
    (hInf_def : ∀ p : M, p ∈ InfNode ↔ IsCodedSeqM r K p ∧
      ∀ n : M, ∃ q ∈ A, n ≤ ExpArith.mUnpair1 q ∧ IsSeqPrefixM K p q)
    {ℓ c : M} (hℓc : ExpArith.mPair ℓ c ∈ InfNode) :
    ∃ d < r, d < ExpArith.exp2 K ∧
      ExpArith.mPair (ℓ + 1) (c + ExpArith.exp2 (K * ℓ) * d) ∈ InfNode := by
  have hI0 : ModelsISigma 0 M 𝒮 := hACA.1.1.1
  obtain ⟨hseq_p, hinf_p⟩ := (hInf_def _).mp hℓc
  rw [isCodedSeqM_iff, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0] at hseq_p
  by_contra hno; push Not at hno
  have hfail_d : ∀ d < r, ∃ N : M, ∀ q ∈ A, N ≤ ExpArith.mUnpair1 q →
      IsSeqPrefixM K (ExpArith.mPair ℓ c) q → ExpArith.seqAt K (ExpArith.mUnpair2 q) ℓ ≠ d := by
    intro d hdr
    by_cases hdK : d < ExpArith.exp2 K
    · have happ := ExpArith.seqAt_append hI0 hseq_p.1 hdK
      have hseq_ext : IsCodedSeqM r K (ExpArith.mPair (ℓ + 1) (c + ExpArith.exp2 (K * ℓ) * d)) := by
        rw [isCodedSeqM_iff, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]
        refine ⟨happ.1, fun i hi ↦ ?_⟩
        rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hi) with hilt | rfl
        · rw [happ.2.2 i hilt]; exact hseq_p.2 i hilt
        · rw [happ.2.1]; exact hdr
      have hnotAll : ¬ ∀ n : M, ∃ q ∈ A, n ≤ ExpArith.mUnpair1 q ∧
          IsSeqPrefixM K (ExpArith.mPair (ℓ + 1) (c + ExpArith.exp2 (K * ℓ) * d)) q :=
        fun h ↦ hno d hdr hdK ((hInf_def _).mpr ⟨hseq_ext, h⟩)
      push Not at hnotAll; obtain ⟨N₀, hN₀⟩ := hnotAll
      refine ⟨N₀ + ℓ + 1, fun q hqA hNq hpref hseq_q ↦ hN₀ q hqA
        (le_trans (le_trans le_self_add (le_of_lt (ExpArith.lt_add_one _))) hNq) ?_⟩
      rw [isSeqPrefixM_iff, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0] at hpref ⊢
      refine ⟨le_trans (by rw [add_assoc]; exact le_add_self) hNq, fun i hi ↦ ?_⟩
      rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hi) with hilt | rfl
      · rw [happ.2.2 i hilt]; exact hpref.2 i hilt
      · rw [happ.2.1, hseq_q]
    · exact ⟨0, fun _ _ _ _ hseq_q ↦ hdK (hseq_q ▸ ExpArith.seqAt_lt hI0 _ _ _)⟩
  let tK : L2Term 5 := .var (Fin.last 0).castSucc.castSucc.castSucc.castSucc
  let tℓ : L2Term 5 := .var (Fin.last 1).castSucc.castSucc.castSucc
  let tp : L2Term 5 := .var (Fin.last 2).castSucc.castSucc
  let tr : L2Term 5 := .var (Fin.last 3).castSucc
  let tt : L2Term 5 := .var (Fin.last 4)
  let ψ : L2Formula 5 1 :=
    .imp (.le tt tr) (L2Formula.ex (L2Formula.bdAllLt tt.lift (L2Formula.all
      (.imp (.mem 0 (.var (Fin.last 7)))
        (.imp (isSeqPrefixFormula tK.lift.lift.lift tp.lift.lift.lift (.var (Fin.last 7)))
          (L2Formula.bdAllLe (.var (Fin.last 7))
            (L2Formula.bdAllLe (L2Term.var (Fin.last 7)).lift
              (.imp (ExpArith.mPairEqFormula (.var (Fin.last 8).castSucc) (.var (Fin.last 9))
                  (L2Term.var (Fin.last 7)).lift.lift)
                (.imp (.le (.var (Fin.last 5).castSucc.castSucc.castSucc.castSucc)
                    (.var (Fin.last 8).castSucc))
                  (.not (ExpArith.seqAtEqFormula tK.lift.lift.lift.lift.lift (.var (Fin.last 9))
                    tℓ.lift.lift.lift.lift.lift
                    (.var (Fin.last 6).castSucc.castSucc.castSucc))))))))))))
  let v0 : Fin 4 → M :=
    Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K) ℓ) (ExpArith.mPair ℓ c)) r
  have hev : ∀ t : M, ψ.Holds (Fin.snoc v0 t) (fun _ ↦ A) ↔
      (t ≤ r → ∃ N : M, ∀ d < t, ∀ q ∈ A, N ≤ ExpArith.mUnpair1 q →
        IsSeqPrefixM K (ExpArith.mPair ℓ c) q → ExpArith.seqAt K (ExpArith.mUnpair2 q) ℓ ≠ d) :=
    fun t ↦ by
      simp only [ψ, tK, tℓ, tp, tr, tt, L2Formula.holds_imp, L2Formula.holds_le, L2Formula.holds_ex,
        L2Formula.holds_bdAllLt, L2Formula.holds_all, L2Formula.holds_mem,
        holds_isSeqPrefixFormula_iff hI0, L2Formula.holds_bdAllLe,
        ExpArith.holds_mPairEqFormula_iff hI0, L2Formula.holds_not,
        ExpArith.holds_seqAtEqFormula_iff hI0, L2Term.eval_lift, L2Term.eval_var, v0, Fin.snoc_last,
        Fin.snoc_castSucc]
      refine imp_congr_right fun _ ↦ exists_congr fun N ↦ forall_congr' fun d ↦
        imp_congr_right fun _ ↦ forall_congr' fun q ↦ imp_congr_right fun _ ↦
          ⟨fun h hNq hpref ↦ h hpref _ (mUnpair1_le hI0 q) _ (mUnpair2_le hI0 q)
              (ExpArith.mPair_mUnpair hI0 q) hNq,
            fun h hpref ℓq _ cq _ hmp hNq ↦ by
              rw [← ExpArith.mUnpair2_mPair hI0 ℓq cq, hmp]
              exact h (by rwa [← ExpArith.mUnpair1_mPair hI0 ℓq cq, hmp] at hNq) hpref⟩
  have hstep : ∀ t : M, ψ.Holds (Fin.snoc v0 t) (fun _ ↦ A) →
      ψ.Holds (Fin.snoc v0 (t + 1)) (fun _ ↦ A) := fun t ht ↦ (hev (t + 1)).mpr fun ht1 ↦ by
    have htr := ExpArith.add_one_le_iff.mp ht1
    obtain ⟨N₁, hN₁⟩ := (hev t).mp ht (le_of_lt htr); obtain ⟨N₂, hN₂⟩ := hfail_d t htr
    refine ⟨N₁ + N₂, fun d hd q hqA hNq hpref ↦ ?_⟩
    rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hd) with hdt | rfl
    · exact hN₁ d hdt q hqA (le_trans le_self_add hNq) hpref
    · exact hN₂ q hqA (le_trans le_add_self hNq) hpref
  obtain ⟨N, hN⟩ := (hev r).mp (modelsInduction_of_aca0 hACA ψ trivial v0 (fun _ ↦ A)
    (fun _ ↦ hA_mem) ((hev 0).mpr fun _ ↦ ⟨0, fun _ hd ↦ absurd hd (not_lt_of_ge zero_le)⟩)
    hstep r) le_rfl
  obtain ⟨q, hqA, hNq, hpref⟩ := hinf_p (N + ℓ + 1)
  have hℓq : ℓ < ExpArith.mUnpair1 q :=
    lt_of_lt_of_le (lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _)) hNq
  exact hN (ExpArith.seqAt K (ExpArith.mUnpair2 q) ℓ) ((hA_seq q hqA).2 ℓ hℓq) q hqA
    (le_trans (le_trans le_self_add (le_of_lt (ExpArith.lt_add_one _))) hNq) hpref rfl

private def leftCodeFormula : L2Formula 3 1 :=
  let tK : L2Term 3 := .var (Fin.last 0).castSucc.castSucc
  let tn : L2Term 3 := .var (Fin.last 1).castSucc
  let tc : L2Term 3 := .var (Fin.last 2)
  (L2Formula.lt tc (.exp2 (.mul tK tn))).and
    ((L2Formula.ex ((ExpArith.mPairEqFormula tn.lift tc.lift (.var (Fin.last 3))).and
        (.mem 0 (.var (Fin.last 3))))).and
      (L2Formula.bdAllLt tn (L2Formula.bdAllLt (.exp2 tK.lift)
        (.imp (ExpArith.seqAtEqFormula tK.lift.lift tc.lift.lift
            (.var (Fin.last 3).castSucc) (.var (Fin.last 4)))
          (L2Formula.bdAllLt (.var (Fin.last 4))
            (L2Formula.bdAllLt (.exp2 (.mul tK.lift.lift.lift
                (.var (Fin.last 3).castSucc.castSucc)))
              (.imp (modMEqFormula tc.lift.lift.lift.lift
                  (.exp2 (.mul tK.lift.lift.lift.lift
                    (.var (Fin.last 3).castSucc.castSucc.castSucc)))
                  (.var (Fin.last 6)))
                (L2Formula.all
                  (.imp (ExpArith.mPairEqFormula
                      (.add (.var (Fin.last 3).castSucc.castSucc.castSucc.castSucc) .one)
                      (.add (.var (Fin.last 6).castSucc)
                        (.mul (.exp2 (.mul tK.lift.lift.lift.lift.lift
                            (.var (Fin.last 3).castSucc.castSucc.castSucc.castSucc)))
                          (.var (Fin.last 5).castSucc.castSucc)))
                      (.var (Fin.last 7)))
                    (.not (.mem 0 (.var (Fin.last 7)))))))))))))

private theorem holds_leftCodeFormula_iff (hI0 : ModelsISigma 0 M 𝒮) (K n c : M)
    (InfNode : Set M) :
    leftCodeFormula.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K) n) c) (fun _ ↦ InfNode) ↔
      c < ExpArith.exp2 (K * n) ∧ ExpArith.mPair n c ∈ InfNode ∧
        ∀ i < n, ∀ d < ExpArith.seqAt K c i,
          ExpArith.mPair (i + 1)
            (ExpArith.modM c (ExpArith.exp2 (K * i)) + ExpArith.exp2 (K * i) * d) ∉ InfNode := by
  simp only [leftCodeFormula, L2Formula.holds_and, L2Formula.holds_lt, L2Formula.holds_ex,
    ExpArith.holds_mPairEqFormula_iff hI0, L2Formula.holds_mem, L2Formula.holds_bdAllLt,
    L2Formula.holds_imp, ExpArith.holds_seqAtEqFormula_iff hI0, L2Formula.holds_all,
    L2Formula.holds_not, L2Term.eval_lift, L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_mul,
    L2Term.eval_add, L2Term.eval_one, Fin.snoc_last, Fin.snoc_castSucc]
  refine and_congr_right fun _ ↦ and_congr
    ⟨fun ⟨_, hmp, hp⟩ ↦ hmp ▸ hp, fun h ↦ ⟨_, rfl, h⟩⟩
    (forall_congr' fun i ↦ imp_congr_right fun _ ↦
      ⟨fun h d hd ↦ ?_, fun h v _ hv d hd u _ hu _ hmp ↦ ?_⟩)
  · have h1 := h (ExpArith.seqAt K c i) (ExpArith.seqAt_lt hI0 _ _ _) rfl d hd
      (ExpArith.modM c (ExpArith.exp2 (K * i))) (ExpArith.modM_lt hI0 (ExpArith.exp2_pos _))
    rw [holds_modMEqFormula_iff hI0 _ _ _ _ _ (ExpArith.exp2_pos _)] at h1
    exact h1 (by simp only [L2Term.eval_lift, L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_mul,
      Fin.snoc_last, Fin.snoc_castSucc]) _ rfl
  · rw [holds_modMEqFormula_iff hI0 _ _ _ _ _ (ExpArith.exp2_pos _)] at hu
    simp only [L2Term.eval_lift, L2Term.eval_var, L2Term.eval_exp2, L2Term.eval_mul, Fin.snoc_last,
      Fin.snoc_castSucc] at hu
    rw [← hmp, ← hu]; exact h d (hv ▸ hd)

private theorem leftCode_agree (hI0 : ModelsISigma 0 M 𝒮) {r K : M} {InfNode : Set M}
    (hInf_seq : ∀ p ∈ InfNode, IsCodedSeqM r K p)
    (hInf_pref : ∀ p₁ p₂ : M, IsCodedSeqM r K p₁ → p₂ ∈ InfNode → IsSeqPrefixM K p₁ p₂ →
      p₁ ∈ InfNode)
    {n₁ c₁ n₂ c₂ : M}
    (h1 : leftCodeFormula.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K) n₁) c₁)
      (fun _ ↦ InfNode))
    (h2 : leftCodeFormula.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K) n₂) c₂)
      (fun _ ↦ InfNode)) :
    ∀ i < n₁, i < n₂ → ExpArith.seqAt K c₁ i = ExpArith.seqAt K c₂ i := by
  obtain ⟨_, h1Inf, h1Min⟩ := (holds_leftCodeFormula_iff hI0 K n₁ c₁ InfNode).mp h1
  obtain ⟨_, h2Inf, h2Min⟩ := (holds_leftCodeFormula_iff hI0 K n₂ c₂ InfNode).mp h2
  by_contra hne; push Not at hne; obtain ⟨i₀, hi₀1, hi₀2, hdiff⟩ := hne
  let neqF : L2Formula 4 0 :=
    (L2Formula.bdExLt (.exp2 (.var (Fin.last 0).castSucc.castSucc.castSucc))
      ((ExpArith.seqAtEqFormula (.var (Fin.last 0).castSucc.castSucc.castSucc.castSucc)
          (.var (Fin.last 1).castSucc.castSucc.castSucc) (.var (Fin.last 3).castSucc)
          (.var (Fin.last 4))).and
        (ExpArith.seqAtEqFormula (.var (Fin.last 0).castSucc.castSucc.castSucc.castSucc)
          (.var (Fin.last 2).castSucc.castSucc) (.var (Fin.last 3).castSucc)
          (.var (Fin.last 4))))).not
  have hneq_ev : ∀ i : M, neqF.Holds
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K) c₁) c₂) i) Fin.elim0 ↔
      ExpArith.seqAt K c₁ i ≠ ExpArith.seqAt K c₂ i := fun i ↦ by
    simp only [neqF, L2Formula.holds_not, L2Formula.holds_bdExLt, L2Formula.holds_and,
      ExpArith.holds_seqAtEqFormula_iff hI0, L2Term.eval_var, L2Term.eval_exp2, Fin.snoc_last,
      Fin.snoc_castSucc]
    exact not_congr ⟨fun ⟨_, _, ha, hb⟩ ↦ ha.trans hb.symm,
      fun h ↦ ⟨_, ExpArith.seqAt_lt hI0 _ _ _, rfl, h.symm⟩⟩
  obtain ⟨i, hi_diff, hi_min⟩ := exists_least_sigma0 hI0 neqF
    (.not (.bdExLt _ (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
      (ExpArith.isSigma0_seqAtEqFormula _ _ _ _))))
    (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K) c₁) c₂) Fin.elim0 (fun j ↦ Fin.elim0 j)
    ⟨i₀, (hneq_ev i₀).mpr hdiff⟩
  have hi_le : i ≤ i₀ := by
    by_contra hgt; exact hi_min i₀ (not_le.mp hgt) ((hneq_ev i₀).mpr hdiff)
  have hmod_eq : ExpArith.modM c₁ (ExpArith.exp2 (K * i)) =
      ExpArith.modM c₂ (ExpArith.exp2 (K * i)) := modM_exp2_eq_of_seqAt_eq hI0 fun j hji ↦ by
    by_contra hdj; exact hi_min j hji ((hneq_ev j).mpr hdj)
  have hpref_in (n c : M) (hcI : ExpArith.mPair n c ∈ InfNode) (hin : i < n) :
      ExpArith.mPair (i + 1) (ExpArith.modM c (ExpArith.exp2 (K * i)) +
        ExpArith.exp2 (K * i) * ExpArith.seqAt K c i) ∈ InfNode := by
    rw [← modM_exp2_succ hI0 K c i]
    refine hInf_pref _ _ ?_ hcI ?_
    · rw [isCodedSeqM_iff, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0]
      refine ⟨ExpArith.modM_lt hI0 (ExpArith.exp2_pos _), fun j hj ↦ ?_⟩
      have hcs := hInf_seq _ hcI
      rw [isCodedSeqM_iff, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0] at hcs
      rw [seqAt_modM_exp2 hI0 hj]
      exact hcs.2 j (lt_of_lt_of_le hj (ExpArith.add_one_le_iff.mpr hin))
    · rw [isSeqPrefixM_iff, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair1_mPair hI0,
        ExpArith.mUnpair2_mPair hI0, ExpArith.mUnpair2_mPair hI0]
      exact ⟨ExpArith.add_one_le_iff.mpr hin, fun j hj ↦ seqAt_modM_exp2 hI0 hj⟩
  rcases lt_trichotomy (ExpArith.seqAt K c₁ i) (ExpArith.seqAt K c₂ i) with hlt | heq | hgt
  · exact h2Min i (lt_of_le_of_lt hi_le hi₀2) _ hlt
      (hmod_eq ▸ hpref_in n₁ c₁ h1Inf (lt_of_le_of_lt hi_le hi₀1))
  · exact (hneq_ev i).mp hi_diff heq
  · exact h1Min i (lt_of_le_of_lt hi_le hi₀1) _ hgt
      (hmod_eq.symm ▸ hpref_in n₂ c₂ h2Inf (lt_of_le_of_lt hi_le hi₀2))

private theorem exists_leftCode (hACA : ModelsACA0 M 𝒮) {r K : M} {A InfNode : Set M}
    (hA_mem : A ∈ 𝒮) (hA_seq : ∀ p ∈ A, IsCodedSeqM r K p)
    (hA_inf : ∀ n : M, ∃ p ∈ A, n ≤ ExpArith.mUnpair1 p) (hInf_mem : InfNode ∈ 𝒮)
    (hInf_def : ∀ p : M, p ∈ InfNode ↔ IsCodedSeqM r K p ∧
      ∀ n : M, ∃ q ∈ A, n ≤ ExpArith.mUnpair1 q ∧ IsSeqPrefixM K p q) :
    ∀ n : M, ∃ c : M, leftCodeFormula.Holds
      (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K) n) c) (fun _ ↦ InfNode) := by
  have hI0 : ModelsISigma 0 M 𝒮 := hACA.1.1.1
  have hbase : leftCodeFormula.ex.Holds (Fin.snoc (Fin.snoc Fin.elim0 K) 0) (fun _ ↦ InfNode) := by
    refine (L2Formula.holds_ex _ _ _).mpr ⟨0, (holds_leftCodeFormula_iff hI0 K 0 0 InfNode).mpr
      ⟨by rw [mul_zero, ExpArith.exp2_zero]; exact zero_lt_one, (hInf_def _).mpr ⟨by
        rw [isCodedSeqM_iff, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0, mul_zero,
          ExpArith.exp2_zero]
        exact ⟨zero_lt_one, fun _ hi ↦ absurd hi (not_lt_of_ge zero_le)⟩,
        fun n ↦ let ⟨q, hqA, hnq⟩ := hA_inf n; ⟨q, hqA, hnq, by
          rw [isSeqPrefixM_iff, ExpArith.mUnpair1_mPair hI0]
          exact ⟨zero_le, fun _ hi ↦ absurd hi (not_lt_of_ge zero_le)⟩⟩⟩,
      fun _ hi ↦ absurd hi (not_lt_of_ge zero_le)⟩⟩
  have hstep : ∀ n : M,
      leftCodeFormula.ex.Holds (Fin.snoc (Fin.snoc Fin.elim0 K) n) (fun _ ↦ InfNode) →
      leftCodeFormula.ex.Holds (Fin.snoc (Fin.snoc Fin.elim0 K) (n + 1)) (fun _ ↦ InfNode) := by
    intro n hn; rw [L2Formula.holds_ex] at hn ⊢; obtain ⟨c, hc⟩ := hn
    obtain ⟨hclt, hcInf, hcMin⟩ := (holds_leftCodeFormula_iff hI0 K n c InfNode).mp hc
    obtain ⟨d₀, _, hd₀K, hd₀Inf⟩ := exists_ext_infNode hACA hA_mem hA_seq hInf_def hcInf
    let extF : L2Formula 4 1 := L2Formula.ex ((ExpArith.mPairEqFormula
      (.add (.var (Fin.last 1).castSucc.castSucc.castSucc) .one)
      (.add (.var (Fin.last 2).castSucc.castSucc) (.mul (.exp2 (.mul
        (.var (Fin.last 0).castSucc.castSucc.castSucc.castSucc)
        (.var (Fin.last 1).castSucc.castSucc.castSucc))) (.var (Fin.last 3).castSucc)))
      (.var (Fin.last 4))).and (.mem 0 (.var (Fin.last 4))))
    let v3 : Fin 3 → M := Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K) n) c
    let extSet : Set M := {d : M | extF.Holds (Fin.snoc v3 d) (fun _ ↦ InfNode)}
    have hext_mem : ∀ d : M, (L2Formula.mem (0 : Fin 1) (.var (Fin.last 0))).Holds
        (Fin.snoc Fin.elim0 d) (fun _ ↦ extSet) ↔
        ExpArith.mPair (n + 1) (c + ExpArith.exp2 (K * n) * d) ∈ InfNode := fun d ↦ by
      simp only [L2Formula.holds_mem, L2Term.eval_var, Fin.snoc_last, extSet, Set.mem_ofPred_eq,
        extF, L2Formula.holds_ex, L2Formula.holds_and, ExpArith.holds_mPairEqFormula_iff hI0,
        L2Term.eval_add, L2Term.eval_one, L2Term.eval_mul, L2Term.eval_exp2, v3, Fin.snoc_castSucc]
      exact ⟨fun ⟨_, hmp, hp⟩ ↦ hmp ▸ hp, fun h ↦ ⟨_, rfl, h⟩⟩
    obtain ⟨d, hd, hdmin⟩ := exists_least_sigma0 hI0 (.mem (0 : Fin 1) (.var (Fin.last 0)))
      (.mem _ _) Fin.elim0 (fun _ ↦ extSet)
      (fun _ ↦ hACA.2 extF v3 (fun _ ↦ InfNode) (fun _ ↦ hInf_mem)) ⟨d₀, (hext_mem d₀).mpr hd₀Inf⟩
    have hdK : d < ExpArith.exp2 K := lt_of_le_of_lt
      (by by_contra hgt; exact hdmin d₀ (not_le.mp hgt) ((hext_mem d₀).mpr hd₀Inf)) hd₀K
    have happ := ExpArith.seqAt_append hI0 hclt hdK
    refine ⟨c + ExpArith.exp2 (K * n) * d,
      (holds_leftCodeFormula_iff hI0 K (n + 1) _ InfNode).mpr ⟨happ.1, (hext_mem d).mp hd,
        fun i hi d' hd' ↦ ?_⟩⟩
    rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hi) with hin | rfl
    · rw [happ.2.2 i hin] at hd'; rw [modM_exp2_append hI0 (le_of_lt hin)]; exact hcMin i hin d' hd'
    · rw [happ.2.1] at hd'
      rw [modM_exp2_append hI0 le_rfl,
        (ExpArith.divM_eq_and_modM_eq (q := 0) (r := c) (by simp) hclt).2]
      exact fun hmem ↦ hdmin d' hd' ((hext_mem d').mpr hmem)
  exact fun n ↦ (L2Formula.holds_ex _ _ _).mp (modelsInduction_of_aca0 hACA leftCodeFormula.ex
    trivial (Fin.snoc Fin.elim0 K) (fun _ ↦ InfNode) (fun _ ↦ hInf_mem) hbase hstep n)

/-- Limit-branch form of König's lemma in $\mathsf{ACA}_0$: given any $A \in \mathcal{S}$ of valid
coded $r$-ary sequences (`IsCodedSeqM r K`) of arbitrarily large lengths, there exists a coded
function $g : M \to M$ bounded by $r$ whose every finite prefix is a prefix of some element of
$A$. -/
theorem ModelsACA0.exists_limit_of_infCodedSeqSet (hACA : ModelsACA0 M 𝒮) {r K : M} {A : Set M}
    (hA_mem : A ∈ 𝒮) (hA_seq : ∀ p ∈ A, IsCodedSeqM r K p)
    (hA_inf : ∀ n : M, ∃ p ∈ A, n ≤ ExpArith.mUnpair1 p) :
    ∃ g : M → M, IsCodedFun M 𝒮 g ∧ (∀ x : M, g x < r) ∧
      ∀ n : M, ∃ c < ExpArith.exp2 (K * n),
        (∀ i < n, ExpArith.seqAt K c i = g i) ∧
        ∃ q ∈ A, IsSeqPrefixM K (ExpArith.mPair n c) q := by
  classical
  have hI0 : ModelsISigma 0 M 𝒮 := hACA.1.1.1
  let infF : L2Formula 3 1 :=
    (isCodedSeqFormula (.var (Fin.last 0).castSucc.castSucc) (.var (Fin.last 1).castSucc)
        (.var (Fin.last 2))).and
      (L2Formula.all (L2Formula.ex ((L2Formula.mem 0 (.var (Fin.last 4))).and
        ((L2Formula.bdExLe (.var (Fin.last 4)) (L2Formula.bdExLe (L2Term.var (Fin.last 4)).lift
          ((ExpArith.mPairEqFormula (.var (Fin.last 5).castSucc) (.var (Fin.last 6))
            (L2Term.var (Fin.last 4)).lift.lift).and
          (.le (.var (Fin.last 3).castSucc.castSucc.castSucc) (.var (Fin.last 5).castSucc))))).and
          (isSeqPrefixFormula (.var (Fin.last 1).castSucc.castSucc.castSucc)
            (.var (Fin.last 2).castSucc.castSucc) (.var (Fin.last 4)))))))
  let InfNode : Set M :=
    {p : M | infF.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 r) K) p) (fun _ ↦ A)}
  have hInf_mem : InfNode ∈ 𝒮 :=
    hACA.2 infF (Fin.snoc (Fin.snoc Fin.elim0 r) K) (fun _ ↦ A) (fun _ ↦ hA_mem)
  have hInf_def : ∀ p : M, p ∈ InfNode ↔ IsCodedSeqM r K p ∧
      ∀ n : M, ∃ q ∈ A, n ≤ ExpArith.mUnpair1 q ∧ IsSeqPrefixM K p q := fun p ↦ by
    simp only [InfNode, Set.mem_ofPred_eq, infF, L2Formula.holds_and,
      holds_isCodedSeqFormula_iff hI0, L2Formula.holds_all, L2Formula.holds_ex,
      L2Formula.holds_mem, L2Formula.holds_bdExLe, ExpArith.holds_mPairEqFormula_iff hI0,
      L2Formula.holds_le, holds_isSeqPrefixFormula_iff hI0, L2Term.eval_var, L2Term.eval_lift,
      Fin.snoc_last, Fin.snoc_castSucc]
    refine and_congr_right fun _ ↦ forall_congr' fun n ↦ exists_congr fun q ↦
      and_congr_right fun _ ↦ and_congr_left fun _ ↦
        ⟨fun ⟨_, _, _, _, hmp, hnℓ⟩ ↦ by rwa [← hmp, ExpArith.mUnpair1_mPair hI0],
          fun hn ↦ ⟨_, mUnpair1_le hI0 q, _, mUnpair2_le hI0 q, ExpArith.mPair_mUnpair hI0 q, hn⟩⟩
  have hInf_pref : ∀ p₁ p₂ : M, IsCodedSeqM r K p₁ → p₂ ∈ InfNode → IsSeqPrefixM K p₁ p₂ →
      p₁ ∈ InfNode := fun p₁ p₂ hseq1 hp2 h12 ↦ (hInf_def _).mpr ⟨hseq1, fun n ↦ by
    obtain ⟨q, hqA, hnq, h2q⟩ := ((hInf_def _).mp hp2).2 n
    exact ⟨q, hqA, hnq, le_trans h12.1 h2q.1,
      fun i hi ↦ (h12.2 i hi).trans (h2q.2 i (lt_of_lt_of_le hi h12.1))⟩⟩
  have hex_left := exists_leftCode hACA hA_mem hA_seq hA_inf hInf_mem hInf_def
  let g : M → M := fun x ↦ ExpArith.seqAt K (Classical.choose (hex_left (x + 1))) x
  have hg_eq : ∀ n c : M, leftCodeFormula.Holds (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K) n) c)
      (fun _ ↦ InfNode) → ∀ i < n, ExpArith.seqAt K c i = g i := fun n c hc i hi ↦
    leftCode_agree hI0 (fun p hp ↦ ((hInf_def p).mp hp).1) hInf_pref hc
      (Classical.choose_spec (hex_left (i + 1))) i hi (ExpArith.lt_add_one i)
  let sub : Fin 3 → L2Term 5 := Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0
    (.var (Fin.last 0).castSucc.castSucc.castSucc.castSucc))
    (.add (.var (Fin.last 2).castSucc.castSucc) .one)) (.var (Fin.last 4))
  let gGrF : L2Formula 2 1 := L2Formula.ex (L2Formula.ex (L2Formula.ex
    ((ExpArith.mPairEqFormula (.var (Fin.last 2).castSucc.castSucc)
        (.var (Fin.last 3).castSucc) (.var (Fin.last 1).castSucc.castSucc.castSucc)).and
      ((leftCodeFormula.substVars sub).and
        (ExpArith.seqAtEqFormula (.var (Fin.last 0).castSucc.castSucc.castSucc.castSucc)
          (.var (Fin.last 4)) (.var (Fin.last 2).castSucc.castSucc)
          (.var (Fin.last 3).castSucc))))))
  have hg_coded : IsCodedFun M 𝒮 g := by
    have hset : {p : M | ∃ x : M, p = ExpArith.mPair x (g x)} =
        {p : M | gGrF.Holds (Fin.snoc (Fin.snoc Fin.elim0 K) p) (fun _ ↦ InfNode)} := by
      ext p
      simp only [Set.mem_ofPred_eq, gGrF, L2Formula.holds_ex, L2Formula.holds_and,
        ExpArith.holds_mPairEqFormula_iff hI0, L2Formula.holds_substVars,
        ExpArith.holds_seqAtEqFormula_iff hI0, L2Term.eval_var, Fin.snoc_last, Fin.snoc_castSucc]
      have hvec (p' x y c : M) : (fun i : Fin 3 ↦ (sub i).eval
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K) p') x) y) c)) =
          Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K) (x + 1)) c := by
        ext i; fin_cases i <;> simp [sub, Fin.snoc]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, g x, Classical.choose (hex_left (x + 1)), hx.symm,
          (hvec p x (g x) _).symm ▸ Classical.choose_spec (hex_left (x + 1)), rfl⟩,
        fun ⟨x, _, c, hmp, hleft, hseq⟩ ↦ ⟨x, by
          rw [hvec] at hleft
          rw [← hmp, ← hseq, hg_eq (x + 1) c hleft x (ExpArith.lt_add_one x)]⟩⟩
    rw [isCodedFun_iff, hset]
    exact hACA.2 gGrF (Fin.snoc Fin.elim0 K) (fun _ ↦ InfNode) (fun _ ↦ hInf_mem)
  refine ⟨g, hg_coded, fun x ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨_, hInf, _⟩ := (holds_leftCodeFormula_iff hI0 K (x + 1) _ InfNode).mp
      (Classical.choose_spec (hex_left (x + 1)))
    have hcs := ((hInf_def _).mp hInf).1
    rw [isCodedSeqM_iff, ExpArith.mUnpair1_mPair hI0, ExpArith.mUnpair2_mPair hI0] at hcs
    exact hcs.2 x (ExpArith.lt_add_one x)
  · obtain ⟨c, hc⟩ := hex_left n
    obtain ⟨hclt, hcInf, _⟩ := (holds_leftCodeFormula_iff hI0 K n c InfNode).mp hc
    obtain ⟨q, hqA, _, hpref⟩ := ((hInf_def _).mp hcInf).2 n
    exact ⟨c, hclt, hg_eq n c hc, q, hqA, hpref⟩

/-- König's lemma for finitely branching coded trees in $\mathsf{ACA}_0$: every infinite
prefix-closed coded $r$-ary tree $T \in \mathcal{S}$ admits a coded infinite branch $g : M \to M$
bounded by $r$ whose every finite prefix belongs to $T$. -/
theorem ModelsACA0.exists_infinite_branch_of_finBranchTree (hACA : ModelsACA0 M 𝒮) {r K : M}
    {T : Set M} (hT : IsInfPrefixClosedTreeM M 𝒮 r K T) :
    ∃ g : M → M, IsCodedFun M 𝒮 g ∧ (∀ x : M, g x < r) ∧
      ∀ n : M, ∃ c < ExpArith.exp2 (K * n),
        (∀ i < n, ExpArith.seqAt K c i = g i) ∧ ExpArith.mPair n c ∈ T := by
  obtain ⟨hT_mem, hT_seq, hT_pref, hT_inf⟩ := hT
  obtain ⟨g, hg_coded, hg_lt, hg_lim⟩ :=
    hACA.exists_limit_of_infCodedSeqSet hT_mem hT_seq hT_inf
  refine ⟨g, hg_coded, hg_lt, fun n ↦ ?_⟩
  obtain ⟨c, hclt, hc_eq, q, hqT, hpref⟩ := hg_lim n
  have hseq : IsCodedSeqM r K (ExpArith.mPair n c) := by
    rw [isCodedSeqM_iff, ExpArith.mUnpair1_mPair hACA.1.1.1, ExpArith.mUnpair2_mPair hACA.1.1.1]
    exact ⟨hclt, fun i hi ↦ (hc_eq i hi).symm ▸ hg_lt i⟩
  exact ⟨c, hclt, hc_eq, hT_pref _ q hseq hqT hpref⟩

/-- Positive witness: the full binary coded tree $\{p \in \mathbb{N} \mid
\mathrm{IsCodedSeqM}\,2\,1\,p\}$ is an infinite prefix-closed coded $2$-ary tree in
$(\mathbb{N}, \mathcal{P}(\mathbb{N}))$. -/
theorem isInfPrefixClosedTreeM_nat_binary :
    IsInfPrefixClosedTreeM ℕ Set.univ 2 1 {p : ℕ | IsCodedSeqM (2 : ℕ) 1 p} := by
  refine ⟨Set.mem_univ _, fun _ hp ↦ hp, fun _ _ hp₁ _ _ ↦ hp₁, fun n ↦ ?_⟩
  refine ⟨ExpArith.mPair n 0, ?_, by rw [ExpArith.mUnpair1_mPair (modelsISigma_nat 0 ∅)]⟩
  rw [Set.mem_ofPred_eq, isCodedSeqM_iff, ExpArith.mUnpair1_mPair (modelsISigma_nat 0 ∅),
    ExpArith.mUnpair2_mPair (modelsISigma_nat 0 ∅)]
  exact ⟨ExpArith.exp2_pos _, fun _ _ ↦ by rw [ExpArith.seqAt_zero]; decide⟩

/-- Negative witness: the empty set is not an infinite prefix-closed coded tree for any $(r, K)$.
-/
theorem not_isInfPrefixClosedTreeM_empty (r K : ℕ) :
    ¬ IsInfPrefixClosedTreeM ℕ Set.univ r K ∅ :=
  fun hT ↦ let ⟨_, hp, _⟩ := hT.2.2.2 0; hp

end KonigsLemmaInACA0
