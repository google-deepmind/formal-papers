module

public import PaperLib.Logic.ReverseMathematics.WeakArithmeticCoding

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Weak-Arithmetic Induction, Collection, Strong Collection, and Bounded Comprehension

This module establishes the standard weak-arithmetic hierarchy equivalences over models
$(M, \mathcal{S})$ of $\mathsf{I}\Sigma^0_0$ and $\mathsf{RCA}_0^*$ in
$\mathcal{L}_2^{\mathrm{exp}}$:
- $\Sigma^0_0$ least- and greatest-number principles (`exists_least_sigma0`,
  `exists_greatest_sigma0`);
- quantifier contraction (`exists_single_ex_of_isSigma1`, `exists_single_all_of_isPi1`,
  `exists_ex_all_of_isSigma2`);
- induction, bounding, strong collection, and bounded $\Sigma^0_2$-comprehension equivalences:
  $\mathsf{I}\Sigma^0_1 \leftrightarrow \mathsf{I}\Pi^0_1$,
  $\mathsf{I}\Sigma^0_1 \to \mathsf{B}\Sigma^0_1$,
  $\mathsf{B}\Sigma^0_2 \to \mathsf{I}\Sigma^0_1$,
  $\mathsf{I}\Sigma^0_1 \leftrightarrow \mathsf{S}\Pi^0_0$,
  $\mathsf{I}\Sigma^0_2 \leftrightarrow \mathsf{S}\Pi^0_1$ (over $\mathsf{I}\Sigma^0_1$),
  and `ModelsISigma.exists_bitmask_iff_of_isSigma2`.

## Main declarations

- `exists_least_sigma0`, `exists_greatest_sigma0`, `exists_single_ex_of_isSigma1`,
  `exists_single_all_of_isPi1`, `exists_ex_all_of_isSigma2`, `modelsISigma_one_iff_modelsIPi_one`,
  `ModelsISigma.modelsBSigma_one`, `ModelsBSigma.modelsISigma_one_of_two`,
  `modelsISigma_one_iff_modelsSPi_zero`, `modelsISigma_two_iff_modelsSPi_one`,
  `ModelsISigma.exists_bitmask_iff_of_isSigma2`: weak-arithmetic induction, bounding, strong
  collection, and bounded $\Sigma^0_2$-comprehension equivalences.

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

section WeakArithmeticEquivalences
variable {M : Type*} [ExpArith M] {𝒮 : Set (Set M)}

/-- $\Sigma^0_0$ least-number principle in any model of $\mathsf{I}\Sigma^0_0$. -/
theorem exists_least_sigma0 (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ}
    (φ : L2Formula (m + 1) k) (hφ : φ.IsSigma0)
    (v : Fin m → M) (S : Fin k → Set M) (hS : ∀ j, S j ∈ 𝒮)
    (hex : ∃ x : M, φ.Holds (Fin.snoc v x) S) :
    ∃ x : M, φ.Holds (Fin.snoc v x) S ∧ ∀ y < x, ¬ φ.Holds (Fin.snoc v y) S := by
  by_contra hno
  let ρ : Fin (m + 1) → Fin (m + 2) :=
    Fin.snoc (fun i ↦ i.castSucc.castSucc) (Fin.last (m + 1))
  let ψ : L2Formula (m + 1) k := L2Formula.bdAllLt (.var (Fin.last m)) (φ.renameVars ρ).not
  have hψ : ψ.IsSigma 0 := L2Formula.IsSigma0.bdAllLt _ (hφ.renameVars ρ).not
  have hev : ∀ t : M, ψ.Holds (Fin.snoc v t) S ↔ ∀ y < t, ¬ φ.Holds (Fin.snoc v y) S := fun t ↦ by
    simp only [ψ, L2Formula.holds_bdAllLt, L2Formula.holds_not, L2Formula.holds_renameVars,
      L2Term.eval_var, Fin.snoc_last]
    refine forall_congr' fun y ↦ imp_congr_right fun _ ↦ not_congr ?_
    have hvec : (Fin.snoc (Fin.snoc v t) y ∘ ρ) = Fin.snoc v y := by
      ext j; cases j using Fin.lastCases <;> simp [ρ]
    rw [hvec]
  have hbase : ψ.Holds (Fin.snoc v 0) S := (hev 0).mpr fun y hy ↦ absurd hy (not_lt_of_ge zero_le)
  have hstep : ∀ t : M, ψ.Holds (Fin.snoc v t) S → ψ.Holds (Fin.snoc v (t + 1)) S := by
    intro t ht; rw [hev]; intro y hy
    rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hy) with hlt | hty
    · exact (hev t).mp ht y hlt
    · exact fun hφt ↦ hno ⟨y, hφt, hty ▸ (hev t).mp ht⟩
  obtain ⟨x, hx⟩ := hex
  exact (hev (x + 1)).mp (hI0 ψ hψ v S hS hbase hstep (x + 1)) x (ExpArith.lt_add_one x) hx

/-- $\Sigma^0_0$ greatest-number principle below $a$ in any model of $\mathsf{I}\Sigma^0_0$. -/
theorem exists_greatest_sigma0 (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ}
    (φ : L2Formula (m + 1) k) (hφ : φ.IsSigma0)
    (v : Fin m → M) (S : Fin k → Set M) (hS : ∀ j, S j ∈ 𝒮) (a : M)
    (hex : ∃ x < a, φ.Holds (Fin.snoc v x) S) :
    ∃ x < a, φ.Holds (Fin.snoc v x) S ∧ ∀ y < a, x < y → ¬ φ.Holds (Fin.snoc v y) S := by
  let ρ : Fin (m + 1) → Fin (m + 3) :=
    Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc) (Fin.last (m + 2))
  let ψ : L2Formula (m + 2) k :=
    L2Formula.bdExLt (.var (Fin.last m).castSucc)
      (.and (.eq (.add (.var (Fin.last (m + 2))) (.var (Fin.last (m + 1)).castSucc))
          (.var (Fin.last m).castSucc.castSucc))
        (φ.renameVars ρ))
  have hψ : ψ.IsSigma0 := .bdExLt _ (.and (.eq _ _) (hφ.renameVars ρ))
  let v0 : Fin (m + 1) → M := Fin.snoc v a
  have hev : ∀ z : M, ψ.Holds (Fin.snoc v0 z) S ↔
      ∃ x < a, x + z = a ∧ φ.Holds (Fin.snoc v x) S := fun z ↦ by
    simp only [ψ, L2Formula.holds_bdExLt, L2Formula.holds_and, L2Formula.holds_eq,
      L2Formula.holds_renameVars, L2Term.eval_var, L2Term.eval_add, v0, Fin.snoc_last,
      Fin.snoc_castSucc]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    have hvec : (Fin.snoc (Fin.snoc (Fin.snoc v a) z) x ∘ ρ) = Fin.snoc v x := by
      ext j; cases j using Fin.lastCases <;> simp [ρ]
    rw [hvec]
  obtain ⟨x₀, hx₀, hφx₀⟩ := hex
  obtain ⟨z, hz, hmin⟩ := exists_least_sigma0 hI0 ψ hψ v0 S hS
    ⟨ExpArith.subM a x₀, (hev _).mpr ⟨x₀, hx₀, ExpArith.add_subM_cancel (le_of_lt hx₀), hφx₀⟩⟩
  obtain ⟨x, hxa, hxz, hφx⟩ := (hev z).mp hz
  refine ⟨x, hxa, hφx, fun y hya hxy hφy ↦ ?_⟩
  have hlt : ExpArith.subM a y < z := by
    by_contra hge
    have hstrict : x + z < y + ExpArith.subM a y :=
      lt_of_lt_of_le (add_lt_add_left hxy z) (add_le_add_right (not_lt.mp hge) y)
    rw [hxz, ExpArith.add_subM_cancel (le_of_lt hya)] at hstrict
    exact lt_irrefl a hstrict
  exact hmin _ hlt ((hev _).mpr ⟨y, hya, ExpArith.add_subM_cancel (le_of_lt hya), hφy⟩)

/-- Quantifier contraction for `IsExClosure IsSigma0` ($\Sigma^0_1$): every $\Sigma^0_1$ formula
is equivalent over $\mathsf{I}\Sigma^0_0$ to a single existential quantifier over a $\Sigma^0_0$
matrix. -/
theorem exists_single_ex_of_isSigma1 (hI0 : ModelsISigma 0 M 𝒮) :
    ∀ {m k : ℕ} {φ : L2Formula m k}, φ.IsSigma 1 →
      ∃ θ : L2Formula (m + 1) k, θ.IsSigma0 ∧
        ∀ (v : Fin m → M) (S : Fin k → Set M), φ.Holds v S ↔ ∃ p : M, θ.Holds (Fin.snoc v p) S := by
  intro m k φ hφ
  induction hφ with
  | @base m k φ h0 =>
    exact ⟨φ.liftVar, h0.liftVar, fun v S ↦ by
      simp only [L2Formula.holds_liftVar]; exact ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩⟩
  | @ex m k φ _ ih =>
    obtain ⟨θ', hθ', hiff⟩ := ih
    let ρ : Fin (m + 2) → Fin (m + 3) :=
      Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc) (Fin.last (m + 1)).castSucc)
        (Fin.last (m + 2))
    let θ : L2Formula (m + 1) k :=
      L2Formula.bdExLe (.var (Fin.last m)) (L2Formula.bdExLe (.var (Fin.last m).castSucc)
        (.and (ExpArith.mPairEqFormula (.var (Fin.last (m + 1)).castSucc) (.var (Fin.last (m + 2)))
            (.var (Fin.last m).castSucc.castSucc))
          (θ'.renameVars ρ)))
    refine ⟨θ, .bdExLe _ (.bdExLe _ (.and (ExpArith.isSigma0_mPairEqFormula _ _ _)
      (hθ'.renameVars ρ))), fun v S ↦ ?_⟩
    simp only [θ, L2Formula.holds_ex, hiff, L2Formula.holds_bdExLe, L2Formula.holds_and,
      ExpArith.holds_mPairEqFormula_iff hI0, L2Formula.holds_renameVars, L2Term.eval_var,
      Fin.snoc_last, Fin.snoc_castSucc]
    have hvec : ∀ p x y : M, (Fin.snoc (Fin.snoc (Fin.snoc v p) x) y ∘ ρ) =
        Fin.snoc (Fin.snoc v x) y := fun p x y ↦ by
      ext j
      cases j using Fin.lastCases with
      | last => simp [ρ]
      | cast j => cases j using Fin.lastCases <;> simp [ρ]
    constructor
    · rintro ⟨x, y, hxy⟩
      refine ⟨ExpArith.mPair x y, x, ExpArith.le_mPair_left hI0 x y, y,
        ExpArith.le_mPair_right hI0 x y, rfl, ?_⟩
      rwa [hvec]
    · rintro ⟨p, x, _, y, _, _, hxy⟩; rw [hvec] at hxy; exact ⟨x, y, hxy⟩

/-- Quantifier contraction for `IsAllClosure IsSigma0` ($\Pi^0_1$): every $\Pi^0_1$ formula is
equivalent over $\mathsf{I}\Sigma^0_0$ to a single universal quantifier over a $\Sigma^0_0$
matrix. -/
theorem exists_single_all_of_isPi1 (hI0 : ModelsISigma 0 M 𝒮) {m k : ℕ} {φ : L2Formula m k}
    (hφ : φ.IsPi 1) :
    ∃ θ : L2Formula (m + 1) k, θ.IsSigma0 ∧
      ∀ (v : Fin m → M) (S : Fin k → Set M), φ.Holds v S ↔ ∀ p : M, θ.Holds (Fin.snoc v p) S := by
  obtain ⟨ψ, hψ, hneg⟩ := L2Formula.exists_isSigma_iff_not_of_isPi hφ
  obtain ⟨θ, hθ, hiff⟩ := exists_single_ex_of_isSigma1 hI0 hψ
  refine ⟨θ.not, hθ.not, fun v S ↦ ?_⟩
  have h := (hneg M v S).symm.trans (hiff v S)
  simp only [L2Formula.holds_not]
  exact ⟨fun hf p hp ↦ (h.mpr ⟨p, hp⟩) hf, fun hall ↦ by
    by_contra hnf; obtain ⟨p, hp⟩ := h.mp hnf; exact hall p hp⟩

/-- Quantifier contraction for $\Sigma^0_2$: every $\Sigma^0_2$ formula is equivalent over
$\mathsf{I}\Sigma^0_0$ to $\exists p,\; \forall q,\; \theta(v, p, q)$ with $\theta \in \Sigma^0_0$.
-/
theorem exists_ex_all_of_isSigma2 (hI0 : ModelsISigma 0 M 𝒮) :
    ∀ {m k : ℕ} {φ : L2Formula m k}, φ.IsSigma 2 →
      ∃ θ : L2Formula (m + 2) k, θ.IsSigma0 ∧
        ∀ (v : Fin m → M) (S : Fin k → Set M),
          φ.Holds v S ↔ ∃ p : M, ∀ q : M, θ.Holds (Fin.snoc (Fin.snoc v p) q) S := by
  intro m k φ hφ
  induction hφ with
  | @base m k φ hpi1 =>
    obtain ⟨θ', hθ', hiff⟩ := exists_single_all_of_isPi1 hI0 hpi1
    let ρ : Fin (m + 1) → Fin (m + 2) :=
      Fin.snoc (fun i ↦ i.castSucc.castSucc) (Fin.last (m + 1))
    refine ⟨θ'.renameVars ρ, hθ'.renameVars ρ, fun v S ↦ ?_⟩
    rw [hiff]
    have hvec : ∀ p q : M, (Fin.snoc (Fin.snoc v p) q ∘ ρ) = Fin.snoc v q := fun p q ↦ by
      ext j; cases j using Fin.lastCases <;> simp [ρ]
    simp only [L2Formula.holds_renameVars, hvec]
    exact ⟨fun h ↦ ⟨0, h⟩, fun ⟨_, h⟩ ↦ h⟩
  | @ex m k φ _ ih =>
    obtain ⟨θ', hθ', hiff⟩ := ih
    let ρ : Fin (m + 3) → Fin (m + 4) :=
      Fin.snoc (Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc.castSucc)
        (Fin.last (m + 2)).castSucc) (Fin.last (m + 3))) (Fin.last (m + 1)).castSucc.castSucc
    let θ : L2Formula (m + 2) k :=
      L2Formula.bdAllLe (.var (Fin.last m).castSucc)
        (L2Formula.bdAllLe (.var (Fin.last m).castSucc.castSucc)
          (.imp (ExpArith.mPairEqFormula (.var (Fin.last (m + 2)).castSucc)
              (.var (Fin.last (m + 3))) (.var (Fin.last m).castSucc.castSucc.castSucc))
            (θ'.renameVars ρ)))
    refine ⟨θ, .bdAllLe _ (.bdAllLe _ (.imp (ExpArith.isSigma0_mPairEqFormula _ _ _)
      (hθ'.renameVars ρ))), fun v S ↦ ?_⟩
    simp only [θ, L2Formula.holds_ex, hiff, L2Formula.holds_bdAllLe, L2Formula.holds_imp,
      ExpArith.holds_mPairEqFormula_iff hI0, L2Formula.holds_renameVars, L2Term.eval_var,
      Fin.snoc_last, Fin.snoc_castSucc]
    have hvec : ∀ p q x y : M, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v p) q) x) y ∘ ρ) =
        Fin.snoc (Fin.snoc (Fin.snoc v x) y) q := fun p q x y ↦ by
      ext j
      cases j using Fin.lastCases with
      | last => simp [ρ]
      | cast j =>
        cases j using Fin.lastCases with
        | last => simp [ρ]
        | cast j => cases j using Fin.lastCases <;> simp [ρ]
    constructor
    · rintro ⟨x, y, hxy⟩
      refine ⟨ExpArith.mPair x y, fun q x₁ _ y₁ _ hmp ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := ExpArith.mPair_injective hI0 hmp
      rw [hvec]; exact hxy q
    · rintro ⟨p, hp⟩
      obtain ⟨x, y, hxp, hyp, hmp⟩ := ExpArith.exists_mPair_eq hI0 p
      refine ⟨x, y, fun q ↦ ?_⟩
      have hq := hp q x hxp y hyp hmp
      rwa [hvec] at hq

/-- Equivalence $\mathsf{I}\Sigma^0_1 \leftrightarrow \mathsf{I}\Pi^0_1$ over
$\mathsf{I}\Sigma^0_0$ via order reversal $t \mapsto a \dot{-} t$ on $[0, a]$. -/
theorem modelsISigma_one_iff_modelsIPi_one (hI0 : ModelsISigma 0 M 𝒮) :
    ModelsISigma 1 M 𝒮 ↔ ModelsIPi 1 M 𝒮 := by
  constructor
  · intro hI1 m k φ hφ v S hS h0 hstep a
    by_contra hna
    obtain ⟨ψ, hψ, hneg⟩ := L2Formula.exists_isSigma_iff_not_of_isPi hφ
    obtain ⟨θ, hθ, hiff⟩ := exists_single_ex_of_isSigma1 hI0 hψ
    let ρ : Fin (m + 2) → Fin (m + 4) :=
      Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc.castSucc) (Fin.last (m + 3)))
        (Fin.last (m + 2)).castSucc
    let γ : L2Formula (m + 2) k :=
      (L2Formula.bdExLe (.var (Fin.last m).castSucc.castSucc)
        (.and (.eq (.add (.var (Fin.last (m + 3))) (.var (Fin.last (m + 1)).castSucc.castSucc))
            (.var (Fin.last m).castSucc.castSucc.castSucc))
          (θ.renameVars ρ))).ex
    have hγ : γ.IsSigma 1 :=
      L2Formula.IsSigma.ex_isSigma0 (.bdExLe _ (.and (.eq _ _) (hθ.renameVars ρ)))
    let v0 : Fin (m + 1) → M := Fin.snoc v a
    have hev : ∀ t : M, γ.Holds (Fin.snoc v0 t) S ↔
        ∃ y ≤ a, y + t = a ∧ ¬ φ.Holds (Fin.snoc v y) S := fun t ↦ by
      simp only [γ, L2Formula.holds_ex, L2Formula.holds_bdExLe, L2Formula.holds_and,
        L2Formula.holds_eq, L2Formula.holds_renameVars, L2Term.eval_var, L2Term.eval_add, v0,
        Fin.snoc_last, Fin.snoc_castSucc]
      have hvec : ∀ p y : M, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) t) p) y ∘ ρ) =
          Fin.snoc (Fin.snoc v y) p := fun p y ↦ by
        ext j
        cases j using Fin.lastCases with
        | last => simp [ρ]
        | cast j => cases j using Fin.lastCases <;> simp [ρ]
      simp only [hvec]
      constructor
      · rintro ⟨p, y, hya, hyt, hθp⟩
        exact ⟨y, hya, hyt, (hneg M _ S).mp ((hiff _ S).mpr ⟨p, hθp⟩)⟩
      · rintro ⟨y, hya, hyt, hnf⟩
        obtain ⟨p, hp⟩ := (hiff _ S).mp ((hneg M _ S).mpr hnf)
        exact ⟨p, y, hya, hyt, hp⟩
    have hbase : γ.Holds (Fin.snoc v0 0) S := (hev 0).mpr ⟨a, le_rfl, add_zero a, hna⟩
    have hst : ∀ t : M, γ.Holds (Fin.snoc v0 t) S → γ.Holds (Fin.snoc v0 (t + 1)) S :=
      fun t ht ↦ (hev (t + 1)).mpr <| by
        obtain ⟨y, hya, hyt, hny⟩ := (hev t).mp ht
        have hypos : 0 < y := lt_of_le_of_ne zero_le fun h0' ↦ hny (h0' ▸ h0)
        obtain ⟨y', hy'⟩ :=
          exists_add_of_le (show 1 ≤ y by simpa using ExpArith.add_one_le_iff.mpr hypos)
        refine ⟨y', le_trans (by rw [hy']; exact le_add_self) hya,
          by rw [← hyt, hy']; ring, fun hφy' ↦ hny ?_⟩
        rw [hy', add_comm 1 y']; exact hstep y' hφy'
    obtain ⟨y, _, hya, hny⟩ := (hev a).mp (hI1 γ hγ v0 S hS hbase hst a)
    have hy0 : y = 0 := ExpArith.add_right_cancel' (hya.trans (zero_add a).symm)
    exact hny (hy0 ▸ h0)
  · intro hIP1 m k φ hφ v S hS h0 hstep a
    by_contra hna
    obtain ⟨ψ, hψ, hneg⟩ := L2Formula.exists_isPi_iff_not_of_isSigma hφ
    obtain ⟨θ, hθ, hiff⟩ := exists_single_all_of_isPi1 hI0 hψ
    let ρ : Fin (m + 2) → Fin (m + 4) :=
      Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc.castSucc) (Fin.last (m + 3)))
        (Fin.last (m + 2)).castSucc
    let γ : L2Formula (m + 2) k :=
      (L2Formula.bdExLe (.var (Fin.last m).castSucc.castSucc)
        (.and (.eq (.add (.var (Fin.last (m + 3))) (.var (Fin.last (m + 1)).castSucc.castSucc))
            (.var (Fin.last m).castSucc.castSucc.castSucc))
          (θ.renameVars ρ))).all
    have hγ : γ.IsPi 1 :=
      L2Formula.IsPi.all_isSigma0 (.bdExLe _ (.and (.eq _ _) (hθ.renameVars ρ)))
    let v0 : Fin (m + 1) → M := Fin.snoc v a
    have hev : ∀ t : M, γ.Holds (Fin.snoc v0 t) S ↔
        ∃ y ≤ a, y + t = a ∧ ¬ φ.Holds (Fin.snoc v y) S := fun t ↦ by
      simp only [γ, L2Formula.holds_all, L2Formula.holds_bdExLe, L2Formula.holds_and,
        L2Formula.holds_eq, L2Formula.holds_renameVars, L2Term.eval_var, L2Term.eval_add, v0,
        Fin.snoc_last, Fin.snoc_castSucc]
      have hvec : ∀ p y : M, (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) t) p) y ∘ ρ) =
          Fin.snoc (Fin.snoc v y) p := fun p y ↦ by
        ext j
        cases j using Fin.lastCases with
        | last => simp [ρ]
        | cast j => cases j using Fin.lastCases <;> simp [ρ]
      simp only [hvec]
      constructor
      · intro hall
        obtain ⟨y, hya, hyt, _⟩ := hall 0
        refine ⟨y, hya, hyt, (hneg M _ S).mp ((hiff _ S).mpr fun p ↦ ?_)⟩
        obtain ⟨y', _, hy't, hθp⟩ := hall p
        rwa [ExpArith.add_right_cancel' (hy't.trans hyt.symm)] at hθp
      · rintro ⟨y, hya, hyt, hnf⟩ p
        exact ⟨y, hya, hyt, (hiff _ S).mp ((hneg M _ S).mpr hnf) p⟩
    have hbase : γ.Holds (Fin.snoc v0 0) S := (hev 0).mpr ⟨a, le_rfl, add_zero a, hna⟩
    have hst : ∀ t : M, γ.Holds (Fin.snoc v0 t) S → γ.Holds (Fin.snoc v0 (t + 1)) S :=
      fun t ht ↦ (hev (t + 1)).mpr <| by
        obtain ⟨y, hya, hyt, hny⟩ := (hev t).mp ht
        have hypos : 0 < y := lt_of_le_of_ne zero_le fun h0' ↦ hny (h0' ▸ h0)
        obtain ⟨y', hy'⟩ :=
          exists_add_of_le (show 1 ≤ y by simpa using ExpArith.add_one_le_iff.mpr hypos)
        refine ⟨y', le_trans (by rw [hy']; exact le_add_self) hya,
          by rw [← hyt, hy']; ring, fun hφy' ↦ hny ?_⟩
        rw [hy', add_comm 1 y']; exact hstep y' hφy'
    obtain ⟨y, _, hya, hny⟩ := (hev a).mp (hIP1 γ hγ v0 S hS hbase hst a)
    have hy0 : y = 0 := ExpArith.add_right_cancel' (hya.trans (zero_add a).symm)
    exact hny (hy0 ▸ h0)

/-- $\mathsf{I}\Sigma^0_1$ implies $\mathsf{B}\Sigma^0_1$ over $\mathsf{I}\Sigma^0_0$. -/
theorem ModelsISigma.modelsBSigma_one (hI0 : ModelsISigma 0 M 𝒮) (hI1 : ModelsISigma 1 M 𝒮) :
    ModelsBSigma 1 M 𝒮 := by
  intro m k φ hφ v S hS a hall
  obtain ⟨θ, hθ, hiff⟩ := exists_single_ex_of_isSigma1 hI0 hφ
  let ρ : Fin (m + 3) → Fin (m + 6) :=
    Fin.snoc (Fin.snoc (Fin.snoc
      (fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (m + 3)).castSucc.castSucc) (Fin.last (m + 4)).castSucc) (Fin.last (m + 5))
  let ψ : L2Formula (m + 2) k :=
    (L2Formula.bdAllLt (.var (Fin.last (m + 1)).castSucc)
      (.imp (L2Formula.lt (.var (Fin.last (m + 3))) (.var (Fin.last m).castSucc.castSucc.castSucc))
        (L2Formula.bdExLt (.var (Fin.last (m + 2)).castSucc)
          (L2Formula.bdExLt (.var (Fin.last (m + 2)).castSucc.castSucc) (θ.renameVars ρ))))).ex
  have hψ : ψ.IsSigma 1 :=
    L2Formula.IsSigma.ex_isSigma0 (.bdAllLt _ (.imp (.lt _ _) (.bdExLt _ (.bdExLt _
      (hθ.renameVars ρ)))))
  let v0 : Fin (m + 1) → M := Fin.snoc v a
  have hev : ∀ t : M, ψ.Holds (Fin.snoc v0 t) S ↔
      ∃ B : M, ∀ x < t, x < a → ∃ y < B, ∃ p < B,
        θ.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) y) p) S := fun t ↦ by
    simp only [ψ, L2Formula.holds_ex, L2Formula.holds_bdAllLt, L2Formula.holds_imp,
      L2Formula.holds_lt, L2Formula.holds_bdExLt, L2Formula.holds_renameVars, L2Term.eval_var,
      v0, Fin.snoc_last, Fin.snoc_castSucc]
    refine exists_congr fun B ↦ forall_congr' fun x ↦ imp_congr_right fun _ ↦
      imp_congr_right fun _ ↦ exists_congr fun y ↦ and_congr_right fun _ ↦
        exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
    have hvec :
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) t) B) x) y) p ∘ ρ) =
          Fin.snoc (Fin.snoc (Fin.snoc v x) y) p := by
      ext j
      cases j using Fin.lastCases with
      | last => simp [ρ]
      | cast j =>
        cases j using Fin.lastCases with
        | last => simp [ρ]
        | cast j => cases j using Fin.lastCases <;> simp [ρ]
    rw [hvec]
  have hbase : ψ.Holds (Fin.snoc v0 0) S :=
    (hev 0).mpr ⟨0, fun x hx ↦ absurd hx (not_lt_of_ge zero_le)⟩
  have hstep : ∀ t : M, ψ.Holds (Fin.snoc v0 t) S → ψ.Holds (Fin.snoc v0 (t + 1)) S :=
    fun t ht ↦ (hev (t + 1)).mpr <| by
      obtain ⟨B, hB⟩ := (hev t).mp ht
      by_cases hta : t < a
      · obtain ⟨y₀, hy₀⟩ := hall t hta
        obtain ⟨p₀, hp₀⟩ := (hiff _ S).mp hy₀
        refine ⟨B + y₀ + p₀ + 1, fun x hx hxa ↦ ?_⟩
        rcases lt_or_eq_of_le (ExpArith.lt_add_one_iff.mp hx) with hlt | rfl
        · obtain ⟨y, hyB, p, hpB, hθxy⟩ := hB x hlt hxa
          have hle : B ≤ B + y₀ + p₀ + 1 :=
            le_trans le_self_add (le_trans le_self_add le_self_add)
          exact ⟨y, lt_of_lt_of_le hyB hle, p, lt_of_lt_of_le hpB hle, hθxy⟩
        · refine ⟨y₀, lt_of_le_of_lt (le_trans le_add_self le_self_add) (ExpArith.lt_add_one _),
            p₀, lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _), hp₀⟩
      · refine ⟨B, fun x hx hxa ↦ hB x ?_ hxa⟩
        exact lt_of_lt_of_le hxa (not_lt.mp hta)
  obtain ⟨B, hB⟩ := (hev a).mp (hI1 ψ hψ v0 S hS hbase hstep a)
  exact ⟨B, fun x hxa ↦ let ⟨y, hyB, p, _, hθp⟩ := hB x hxa hxa; ⟨y, hyB, (hiff _ S).mpr ⟨p, hθp⟩⟩⟩

/-- Equivalence $\mathsf{I}\Sigma^0_1 \leftrightarrow \mathsf{S}\Pi^0_0$ over
$\mathsf{I}\Sigma^0_0$. -/
theorem modelsISigma_one_iff_modelsSPi_zero (hI0 : ModelsISigma 0 M 𝒮) :
    ModelsISigma 1 M 𝒮 ↔ ModelsSPi 0 M 𝒮 := by
  constructor
  · intro hI1 m k φ hφ v S hS a
    let ρ : Fin (m + 2) → Fin (m + 6) :=
      Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
        (Fin.last (m + 4)).castSucc) (Fin.last (m + 5))
    let P : L2Formula (m + 2) k :=
      (L2Formula.bdExLt (.exp2 (.var (Fin.last m).castSucc.castSucc))
        (.and (ExpArith.cardMaskEqFormula (.var (Fin.last m).castSucc.castSucc.castSucc)
            (.var (Fin.last (m + 3))) (.var (Fin.last (m + 1)).castSucc.castSucc))
          (L2Formula.bdAllLt (.var (Fin.last m).castSucc.castSucc.castSucc)
            (.imp (ExpArith.bitMEqFormula (.var (Fin.last (m + 3)).castSucc)
                (.var (Fin.last (m + 4))) .one)
              (L2Formula.bdExLt (.var (Fin.last (m + 2)).castSucc.castSucc)
                (φ.renameVars ρ)))))).ex
    have hP : P.IsSigma 1 :=
      L2Formula.IsSigma.ex_isSigma0 (.bdExLt _ (.and (ExpArith.isSigma0_cardMaskEqFormula _ _ _)
        (.bdAllLt _ (.imp (ExpArith.isSigma0_bitMEqFormula _ _ _) (.bdExLt _ (hφ.renameVars ρ))))))
    let v0 : Fin (m + 1) → M := Fin.snoc v a
    have hev : ∀ t : M, P.Holds (Fin.snoc v0 t) S ↔
        ∃ d : M, ∃ A < ExpArith.exp2 a, ExpArith.cardMask a A = t ∧
          ∀ x < a, ExpArith.bitM A x = 1 →
            ∃ y < d, φ.Holds (Fin.snoc (Fin.snoc v x) y) S := fun t ↦ by
      simp only [P, L2Formula.holds_ex, L2Formula.holds_bdExLt, L2Formula.holds_and,
        ExpArith.holds_cardMaskEqFormula_iff hI0, L2Formula.holds_bdAllLt, L2Formula.holds_imp,
        ExpArith.holds_bitMEqFormula_iff hI0, L2Formula.holds_renameVars, L2Term.eval_var,
        L2Term.eval_exp2, L2Term.eval_one, v0, Fin.snoc_last, Fin.snoc_castSucc]
      refine exists_congr fun d ↦ exists_congr fun A ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ forall_congr' fun x ↦ imp_congr_right fun _ ↦
          imp_congr_right fun _ ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
      have hvec : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) t) d) A) x) y ∘
          ρ) = Fin.snoc (Fin.snoc v x) y := by
        ext j
        cases j using Fin.lastCases with
        | last => simp [ρ]
        | cast j => cases j using Fin.lastCases <;> simp [ρ]
      rw [hvec]
    have hbase : P.Holds (Fin.snoc v0 0) S := (hev 0).mpr
      ⟨0, 0, ExpArith.exp2_pos a, ExpArith.cardMask_zero hI0 a,
        fun x _ h1 ↦ by rw [ExpArith.bitM_zero] at h1; exact absurd h1 zero_ne_one⟩
    have hnot : ¬ P.Holds (Fin.snoc v0 (a + 1)) S := fun h ↦ by
      obtain ⟨_, A, _, hcard, _⟩ := (hev (a + 1)).mp h
      exact not_lt_of_ge (hcard ▸ ExpArith.cardMask_le hI0 a A) (ExpArith.lt_add_one a)
    have hmax : ∃ t : M, P.Holds (Fin.snoc v0 t) S ∧ ¬ P.Holds (Fin.snoc v0 (t + 1)) S := by
      by_contra hno; push Not at hno
      exact hnot (hI1 P hP v0 S hS hbase hno (a + 1))
    obtain ⟨t, ht, ht1⟩ := hmax
    obtain ⟨d, A, hA, hcard, hsat⟩ := (hev t).mp ht
    refine ⟨d, fun x hxa ⟨y₀, hy₀⟩ ↦ ?_⟩
    rcases ExpArith.bitM_eq_zero_or_one hI0 A x with hbit0 | hbit1
    · exfalso; apply ht1; rw [hev]
      obtain ⟨hA', _, hother⟩ := ExpArith.bitM_add_exp2 hI0 hxa hA hbit0
      refine ⟨d + y₀ + 1, A + ExpArith.exp2 x, hA',
        by rw [ExpArith.cardMask_add_exp2 hI0 hxa hA hbit0, hcard], fun x' hx' h1 ↦ ?_⟩
      by_cases hxx' : x' = x
      · subst hxx'; exact ⟨y₀, lt_of_le_of_lt le_add_self (ExpArith.lt_add_one _), hy₀⟩
      · rw [hother x' hxx'] at h1
        obtain ⟨y, hyd, hφy⟩ := hsat x' hx' h1
        exact ⟨y, lt_of_lt_of_le hyd (le_trans le_self_add le_self_add), hφy⟩
    · exact hsat x hxa hbit1
  · intro hS0 m k φ hφ v S hS h0 hstep a
    obtain ⟨θ, hθ, hiff⟩ := exists_single_ex_of_isSigma1 hI0 hφ
    obtain ⟨d, hd⟩ := hS0 θ hθ v S hS (a + 1)
    let ρ : Fin (m + 2) → Fin (m + 4) :=
      Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc.castSucc)
        (Fin.last (m + 2)).castSucc) (Fin.last (m + 3))
    let ψ : L2Formula (m + 3) k :=
      .imp (.le (.var (Fin.last (m + 2))) (.var (Fin.last m).castSucc.castSucc))
        (L2Formula.bdExLt (.var (Fin.last (m + 1)).castSucc) (θ.renameVars ρ))
    have hψ : ψ.IsSigma 0 := L2Formula.IsSigma0.imp (.le _ _) (.bdExLt _ (hθ.renameVars ρ))
    let v0 : Fin (m + 2) → M := Fin.snoc (Fin.snoc v a) d
    have hev : ∀ x : M, ψ.Holds (Fin.snoc v0 x) S ↔
        (x ≤ a → ∃ y < d, θ.Holds (Fin.snoc (Fin.snoc v x) y) S) := fun x ↦ by
      simp only [ψ, L2Formula.holds_imp, L2Formula.holds_le, L2Formula.holds_bdExLt,
        L2Formula.holds_renameVars, L2Term.eval_var, v0, Fin.snoc_last, Fin.snoc_castSucc]
      refine imp_congr_right fun _ ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
      have hvec : (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) d) x) y ∘ ρ) =
          Fin.snoc (Fin.snoc v x) y := by
        ext j
        cases j using Fin.lastCases with
        | last => simp [ρ]
        | cast j => cases j using Fin.lastCases <;> simp [ρ]
      rw [hvec]
    have hbase : ψ.Holds (Fin.snoc v0 0) S := (hev 0).mpr fun _ ↦
      hd 0 (ExpArith.lt_add_one_iff.mpr zero_le) ((hiff _ S).mp h0)
    have hst : ∀ x : M, ψ.Holds (Fin.snoc v0 x) S → ψ.Holds (Fin.snoc v0 (x + 1)) S :=
      fun x hx ↦ (hev (x + 1)).mpr fun hx1 ↦ by
        obtain ⟨y, _, hθy⟩ := (hev x).mp hx (le_trans (le_of_lt (ExpArith.lt_add_one x)) hx1)
        exact hd (x + 1) (ExpArith.lt_add_one_iff.mpr hx1)
          ((hiff _ S).mp (hstep x ((hiff _ S).mpr ⟨y, hθy⟩)))
    obtain ⟨y, _, hθy⟩ := (hev a).mp (hI0 ψ hψ v0 S hS hbase hst a) le_rfl
    exact (hiff _ S).mpr ⟨y, hθy⟩

/-- $\mathsf{B}\Sigma^0_2$ implies $\mathsf{I}\Sigma^0_1$ over $\mathsf{I}\Sigma^0_0$. -/
theorem ModelsBSigma.modelsISigma_one_of_two (hI0 : ModelsISigma 0 M 𝒮)
    (hB2 : ModelsBSigma 2 M 𝒮) : ModelsISigma 1 M 𝒮 := by
  refine (modelsISigma_one_iff_modelsSPi_zero hI0).mpr fun {m k} φ hφ v S hS a ↦ ?_
  let ρ : Fin (m + 2) → Fin (m + 3) :=
    Fin.snoc (Fin.snoc (fun i ↦ i.castSucc.castSucc.castSucc) (Fin.last m).castSucc.castSucc)
      (Fin.last (m + 2))
  let ψ : L2Formula (m + 2) k := (φ.liftVar.or (φ.renameVars ρ).not).all
  have hψ : ψ.IsSigma 2 :=
    L2Formula.IsSigma.of_isPi (L2Formula.IsPi.all_isSigma0 (hφ.liftVar.or (hφ.renameVars ρ).not))
  have hev : ∀ x y : M, ψ.Holds (Fin.snoc (Fin.snoc v x) y) S ↔
      ∀ z : M, φ.Holds (Fin.snoc (Fin.snoc v x) y) S ∨ ¬ φ.Holds (Fin.snoc (Fin.snoc v x) z) S := by
    intro x y
    simp only [ψ, L2Formula.holds_all, L2Formula.holds_or, L2Formula.holds_liftVar,
      L2Formula.holds_not, L2Formula.holds_renameVars]
    refine forall_congr' fun z ↦ or_congr_right (not_congr ?_)
    have hvec : (Fin.snoc (Fin.snoc (Fin.snoc v x) y) z ∘ ρ) = Fin.snoc (Fin.snoc v x) z := by
      ext j
      cases j using Fin.lastCases with
      | last => simp [ρ]
      | cast j => cases j using Fin.lastCases <;> simp [ρ]
    rw [hvec]
  obtain ⟨b, hb⟩ := hB2 ψ hψ v S hS a fun x _ ↦ by
    by_cases h : ∃ y : M, φ.Holds (Fin.snoc (Fin.snoc v x) y) S
    · obtain ⟨y, hy⟩ := h; exact ⟨y, (hev x y).mpr fun _ ↦ Or.inl hy⟩
    · exact ⟨0, (hev x 0).mpr fun z ↦ Or.inr fun hz ↦ h ⟨z, hz⟩⟩
  refine ⟨b, fun x hxa ⟨z₀, hz₀⟩ ↦ ?_⟩
  obtain ⟨y, hyb, hψy⟩ := hb x hxa
  exact ⟨y, hyb, ((hev x y).mp hψy z₀).resolve_right (not_not.mpr hz₀)⟩

private theorem exists_seq_update (hI0 : ModelsISigma 0 M 𝒮) {K c a x₀ y₀ K' : M}
    (hK : K ≤ K') (hy₀ : y₀ < ExpArith.exp2 K') :
    ∃ c' < ExpArith.exp2 (K' * a),
      ∀ x < a, (x = x₀ → ExpArith.seqAt K' c' x = y₀) ∧
        (x ≠ x₀ → ExpArith.seqAt K' c' x = ExpArith.seqAt K c x) := by
  let φ : L2Formula 6 0 :=
    (L2Formula.and (.eq (.var (Fin.last 4).castSucc) (.var (Fin.last 2).castSucc.castSucc.castSucc))
      (.eq (.var (Fin.last 5)) (.var (Fin.last 3).castSucc.castSucc))).or
    (L2Formula.and (.not (.eq (.var (Fin.last 4).castSucc)
        (.var (Fin.last 2).castSucc.castSucc.castSucc)))
      (ExpArith.seqAtEqFormula (.var (Fin.last 0).castSucc.castSucc.castSucc.castSucc.castSucc)
        (.var (Fin.last 1).castSucc.castSucc.castSucc.castSucc)
        (.var (Fin.last 4).castSucc) (.var (Fin.last 5))))
  have hφ : φ.IsSigma0 :=
    (L2Formula.IsSigma0.and (.eq _ _) (.eq _ _)).or
      (L2Formula.IsSigma0.and (L2Formula.IsSigma0.eq _ _).not
        (ExpArith.isSigma0_seqAtEqFormula _ _ _ _))
  let v : Fin 4 → M := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 K) c) x₀) y₀
  have hev : ∀ x val : M, φ.Holds (Fin.snoc (Fin.snoc v x) val) Fin.elim0 ↔
      (x = x₀ ∧ val = y₀) ∨ (x ≠ x₀ ∧ ExpArith.seqAt K c x = val) := fun x val ↦ by
    simp only [φ, L2Formula.holds_or, L2Formula.holds_and, L2Formula.holds_eq, L2Formula.holds_not,
      ExpArith.holds_seqAtEqFormula_iff hI0, L2Term.eval_var, v, Fin.snoc_last, Fin.snoc_castSucc]
  obtain ⟨c', hc', hsat⟩ := ExpArith.exists_seq_code_of_isigma0 hI0 φ hφ v Fin.elim0
    (fun j ↦ Fin.elim0 j) K' a fun x _ ↦ by
      by_cases hx : x = x₀
      · exact ⟨y₀, hy₀, (hev x y₀).mpr (Or.inl ⟨hx, rfl⟩)⟩
      · exact ⟨ExpArith.seqAt K c x, lt_of_lt_of_le (ExpArith.seqAt_lt hI0 K c x)
          (ExpArith.exp2_mono hK), (hev x _).mpr (Or.inr ⟨hx, rfl⟩)⟩
  refine ⟨c', hc', fun x hxa ↦ ?_⟩
  rcases (hev x _).mp (hsat x hxa) with ⟨hx, hval⟩ | ⟨hne, hval⟩
  · exact ⟨fun _ ↦ hval, fun hne ↦ absurd hx hne⟩
  · exact ⟨fun hx ↦ absurd hx hne, fun _ ↦ hval.symm⟩

private theorem exists_bitmask_and_seq_of_sigma0 (hI0 : ModelsISigma 0 M 𝒮)
    (hI2 : ModelsISigma 2 M 𝒮) {m k : ℕ} (θ : L2Formula (m + 3) k) (hθ : θ.IsSigma0)
    (v : Fin m → M) (S : Fin k → Set M) (hS : ∀ j, S j ∈ 𝒮) (a : M) :
    ∃ K c A : M, A < ExpArith.exp2 a ∧
      (∀ x < a, ExpArith.bitM A x = 1 ↔
        ∃ y : M, ∀ q : M, θ.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) y) q) S) ∧
      (∀ x < a, ExpArith.bitM A x = 1 →
        ∀ q : M, θ.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) (ExpArith.seqAt K c x)) q) S) := by
  let ρ : Fin (m + 3) → Fin (m + 8) :=
    Fin.snoc (Fin.snoc (Fin.snoc
      (fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
      (Fin.last (m + 6)).castSucc) (Fin.last (m + 7))) (Fin.last (m + 5)).castSucc.castSucc
  let body : L2Formula (m + 6) k :=
    .and (L2Formula.lt (.var (Fin.last (m + 3)).castSucc.castSucc)
        (.exp2 (.mul (.var (Fin.last (m + 2)).castSucc.castSucc.castSucc)
          (.var (Fin.last m).castSucc.castSucc.castSucc.castSucc.castSucc))))
      (.and (L2Formula.lt (.var (Fin.last (m + 4)).castSucc)
          (.exp2 (.var (Fin.last m).castSucc.castSucc.castSucc.castSucc.castSucc)))
        (.and (ExpArith.cardMaskEqFormula
            (.var (Fin.last m).castSucc.castSucc.castSucc.castSucc.castSucc)
            (.var (Fin.last (m + 4)).castSucc)
            (.var (Fin.last (m + 1)).castSucc.castSucc.castSucc.castSucc))
          (L2Formula.bdAllLt (.var (Fin.last m).castSucc.castSucc.castSucc.castSucc.castSucc)
            (.imp (ExpArith.bitMEqFormula (.var (Fin.last (m + 4)).castSucc.castSucc)
                (.var (Fin.last (m + 6))) .one)
              (L2Formula.bdExLt
                (.exp2 (.var (Fin.last (m + 2)).castSucc.castSucc.castSucc.castSucc))
                (.and (ExpArith.seqAtEqFormula
                    (.var (Fin.last (m + 2)).castSucc.castSucc.castSucc.castSucc.castSucc)
                    (.var (Fin.last (m + 3)).castSucc.castSucc.castSucc.castSucc)
                    (.var (Fin.last (m + 6)).castSucc) (.var (Fin.last (m + 7))))
                  (θ.renameVars ρ)))))))
  have hbody : body.IsSigma0 :=
    .and (.lt _ _) (.and (.lt _ _) (.and (ExpArith.isSigma0_cardMaskEqFormula _ _ _)
      (.bdAllLt _ (.imp (ExpArith.isSigma0_bitMEqFormula _ _ _)
        (.bdExLt _ (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _) (hθ.renameVars ρ)))))))
  let P : L2Formula (m + 2) k := body.all.ex.ex.ex
  have hP : P.IsSigma 2 := (L2Formula.IsSigma.of_isPi (L2Formula.IsPi.all_isSigma0 hbody)).ex.ex.ex
  let v0 : Fin (m + 1) → M := Fin.snoc v a
  have hev : ∀ t : M, P.Holds (Fin.snoc v0 t) S ↔
      ∃ K c A : M, c < ExpArith.exp2 (K * a) ∧ A < ExpArith.exp2 a ∧
        ExpArith.cardMask a A = t ∧
        ∀ x < a, ExpArith.bitM A x = 1 →
          ∀ q : M, θ.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) (ExpArith.seqAt K c x)) q) S := by
    intro t
    simp only [P, body, L2Formula.holds_ex, L2Formula.holds_all, L2Formula.holds_and,
      L2Formula.holds_lt, ExpArith.holds_cardMaskEqFormula_iff hI0, L2Formula.holds_bdAllLt,
      L2Formula.holds_imp, ExpArith.holds_bitMEqFormula_iff hI0, L2Formula.holds_bdExLt,
      ExpArith.holds_seqAtEqFormula_iff hI0, L2Formula.holds_renameVars, L2Term.eval_var,
      L2Term.eval_exp2, L2Term.eval_mul, L2Term.eval_one, v0, Fin.snoc_last, Fin.snoc_castSucc]
    refine exists_congr fun K ↦ exists_congr fun c ↦ exists_congr fun A ↦ ?_
    have hvec : ∀ q x y : M,
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) t)
          K) c) A) q) x) y ∘ ρ) = Fin.snoc (Fin.snoc (Fin.snoc v x) y) q := fun q x y ↦ by
      ext j
      cases j using Fin.lastCases with
      | last => simp [ρ]
      | cast j =>
        cases j using Fin.lastCases with
        | last => simp [ρ]
        | cast j => cases j using Fin.lastCases <;> simp [ρ]
    simp only [hvec]
    constructor
    · intro hall
      have h0 := hall 0
      refine ⟨h0.1, h0.2.1, h0.2.2.1, fun x hxa h1 q ↦ ?_⟩
      obtain ⟨y, _, hseq, hθy⟩ := (hall q).2.2.2 x hxa h1
      rwa [hseq]
    · rintro ⟨hc, hA, hcard, hsat⟩ q
      exact ⟨hc, hA, hcard, fun x hxa h1 ↦
        ⟨ExpArith.seqAt K c x, ExpArith.seqAt_lt hI0 K c x, rfl, hsat x hxa h1 q⟩⟩
  have hbase : P.Holds (Fin.snoc v0 0) S := (hev 0).mpr
    ⟨0, 0, 0, ExpArith.exp2_pos _, ExpArith.exp2_pos a, ExpArith.cardMask_zero hI0 a,
      fun _ _ h1 ↦ by rw [ExpArith.bitM_zero] at h1; exact absurd h1 zero_ne_one⟩
  have hnot : ¬ P.Holds (Fin.snoc v0 (a + 1)) S := fun h ↦ by
    obtain ⟨_, _, A, _, _, hcard, _⟩ := (hev (a + 1)).mp h
    exact not_lt_of_ge (hcard ▸ ExpArith.cardMask_le hI0 a A) (ExpArith.lt_add_one a)
  have hmax : ∃ t : M, P.Holds (Fin.snoc v0 t) S ∧ ¬ P.Holds (Fin.snoc v0 (t + 1)) S := by
    by_contra hno; push Not at hno
    exact hnot (hI2 P hP v0 S hS hbase hno (a + 1))
  obtain ⟨t, ht, ht1⟩ := hmax
  obtain ⟨K, c, A, _, hA, hcard, hsat⟩ := (hev t).mp ht
  refine ⟨K, c, A, hA, fun x hxa ↦ ⟨fun h1 ↦ ⟨ExpArith.seqAt K c x, hsat x hxa h1⟩, ?_⟩, hsat⟩
  rintro ⟨y₀, hy₀⟩
  rcases ExpArith.bitM_eq_zero_or_one hI0 A x with hbit0 | hbit1
  · exfalso; apply ht1; rw [hev]
    obtain ⟨hA', _, hother⟩ := ExpArith.bitM_add_exp2 hI0 hxa hA hbit0
    set K' := K + y₀ + 1
    have hK' : K ≤ K' := le_trans le_self_add le_self_add
    have hy₀' : y₀ < ExpArith.exp2 K' :=
      lt_of_le_of_lt (le_trans le_add_self le_self_add) (ExpArith.lt_exp2 K')
    obtain ⟨c', hc', hupd⟩ := exists_seq_update hI0 (c := c) (a := a) (x₀ := x) hK' hy₀'
    refine ⟨K', c', A + ExpArith.exp2 x, hc', hA',
      by rw [ExpArith.cardMask_add_exp2 hI0 hxa hA hbit0, hcard], fun x' hx' h1 q ↦ ?_⟩
    by_cases hxx' : x' = x
    · subst hxx'; rw [(hupd x' hx').1 rfl]; exact hy₀ q
    · rw [hother x' hxx'] at h1; rw [(hupd x' hx').2 hxx']; exact hsat x' hx' h1 q
  · exact hbit1

/-- Bounded $\Sigma^0_2$-comprehension from $\mathsf{I}\Sigma^0_0 + \mathsf{I}\Sigma^0_2$:
for every $\Sigma^0_2$ formula $\varphi(v, x)$ and bound $a$, there exists a bitmask $A < 2^a$
encoding $\{x < a \mid \varphi(v, x)\}$. -/
theorem ModelsISigma.exists_bitmask_iff_of_isSigma2 (hI0 : ModelsISigma 0 M 𝒮)
    (hI2 : ModelsISigma 2 M 𝒮) {m k : ℕ} (φ : L2Formula (m + 1) k) (hφ : φ.IsSigma 2)
    (v : Fin m → M) (S : Fin k → Set M) (hS : ∀ j, S j ∈ 𝒮) (a : M) :
    ∃ A < ExpArith.exp2 a, ∀ x < a, ExpArith.bitM A x = 1 ↔ φ.Holds (Fin.snoc v x) S := by
  obtain ⟨θ, hθ, hiff⟩ := exists_ex_all_of_isSigma2 hI0 hφ
  obtain ⟨_, _, A, hA, hbit, _⟩ := exists_bitmask_and_seq_of_sigma0 hI0 hI2 θ hθ v S hS a
  exact ⟨A, hA, fun x hxa ↦ (hbit x hxa).trans (hiff (Fin.snoc v x) S).symm⟩

/-- Equivalence $\mathsf{I}\Sigma^0_2 \leftrightarrow \mathsf{S}\Pi^0_1$ over
$\mathsf{I}\Sigma^0_0 + \mathsf{I}\Sigma^0_1$. -/
theorem modelsISigma_two_iff_modelsSPi_one (hI0 : ModelsISigma 0 M 𝒮) (hI1 : ModelsISigma 1 M 𝒮) :
    ModelsISigma 2 M 𝒮 ↔ ModelsSPi 1 M 𝒮 := by
  constructor
  · intro hI2 m k φ hφ v S hS a
    obtain ⟨θ, hθ, hiff⟩ := exists_single_all_of_isPi1 hI0 hφ
    obtain ⟨K, c, A, _, hbit, hsat⟩ := exists_bitmask_and_seq_of_sigma0 hI0 hI2 θ hθ v S hS a
    refine ⟨ExpArith.exp2 K, fun x hxa ⟨y₀, hy₀⟩ ↦ ?_⟩
    have h1 : ExpArith.bitM A x = 1 :=
      (hbit x hxa).mpr ⟨y₀, (hiff (Fin.snoc (Fin.snoc v x) y₀) S).mp hy₀⟩
    exact ⟨ExpArith.seqAt K c x, ExpArith.seqAt_lt hI0 K c x, (hiff _ S).mpr (hsat x hxa h1)⟩
  · intro hS1 m k φ hφ v S hS h0 hstep a
    obtain ⟨θ, hθ, hiff⟩ := exists_ex_all_of_isSigma2 hI0 hφ
    obtain ⟨d, hd⟩ := hS1 θ.all (L2Formula.IsPi.all_isSigma0 hθ) v S hS (a + 1)
    have hB1 : ModelsBSigma 1 M 𝒮 := ModelsISigma.modelsBSigma_one hI0 hI1
    have hIP1 : ModelsIPi 1 M 𝒮 := (modelsISigma_one_iff_modelsIPi_one hI0).mp hI1
    let ρ : Fin (m + 3) → Fin (m + 6) :=
      Fin.snoc (Fin.snoc (Fin.snoc
        (fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
        (Fin.last (m + 2)).castSucc.castSucc.castSucc) (Fin.last (m + 4)).castSucc)
        (Fin.last (m + 5))
    let ψ : L2Formula (m + 3) k :=
      (L2Formula.imp (.le (.var (Fin.last (m + 2)).castSucc)
          (.var (Fin.last m).castSucc.castSucc.castSucc))
        (L2Formula.bdExLt (.var (Fin.last (m + 1)).castSucc.castSucc)
          (L2Formula.bdAllLt (.var (Fin.last (m + 3)).castSucc) (θ.renameVars ρ)))).all
    have hψ : ψ.IsPi 1 :=
      L2Formula.IsPi.all_isSigma0 (.imp (.le _ _) (.bdExLt _ (.bdAllLt _ (hθ.renameVars ρ))))
    let v0 : Fin (m + 2) → M := Fin.snoc (Fin.snoc v a) d
    have hev : ∀ x : M, ψ.Holds (Fin.snoc v0 x) S ↔
        (x ≤ a → ∀ B : M, ∃ y < d, ∀ q < B,
          θ.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) y) q) S) := fun x ↦ by
      simp only [ψ, L2Formula.holds_all, L2Formula.holds_imp, L2Formula.holds_le,
        L2Formula.holds_bdExLt, L2Formula.holds_bdAllLt, L2Formula.holds_renameVars,
        L2Term.eval_var, v0, Fin.snoc_last, Fin.snoc_castSucc]
      have hvec : ∀ B y q : M,
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc v a) d) x) B) y) q ∘ ρ) =
            Fin.snoc (Fin.snoc (Fin.snoc v x) y) q := fun B y q ↦ by
        ext j
        cases j using Fin.lastCases with
        | last => simp [ρ]
        | cast j =>
          cases j using Fin.lastCases with
          | last => simp [ρ]
          | cast j => cases j using Fin.lastCases <;> simp [ρ]
      simp only [hvec]
      exact ⟨fun h hxa B ↦ h B hxa, fun h B hxa ↦ h hxa B⟩
    have hpull : ∀ x ≤ a,
        (∀ B : M, ∃ y < d, ∀ q < B, θ.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) y) q) S) →
        φ.Holds (Fin.snoc v x) S := fun x _ hB ↦ by
      by_contra hnf
      have hno : ∀ y < d, ∃ q : M, θ.not.Holds (Fin.snoc (Fin.snoc (Fin.snoc v x) y) q) S :=
        fun y _ ↦ by
          by_contra hnotq; push Not at hnotq
          exact hnf ((hiff _ S).mpr ⟨y, fun q ↦ by
            simpa only [L2Formula.holds_not, not_not] using hnotq q⟩)
      obtain ⟨B, hB'⟩ := hB1 θ.not (L2Formula.IsSigma.of_isSigma0 hθ.not) (Fin.snoc v x) S hS d hno
      obtain ⟨y, hyd, hq⟩ := hB B
      obtain ⟨q, hqB, hnt⟩ := hB' y hyd
      exact hnt (hq q hqB)
    have hbase : ψ.Holds (Fin.snoc v0 0) S := (hev 0).mpr fun _ B ↦ by
      obtain ⟨y, hyd, hθy⟩ := hd 0 (ExpArith.lt_add_one_iff.mpr zero_le) ((hiff _ S).mp h0)
      exact ⟨y, hyd, fun q _ ↦ hθy q⟩
    have hst : ∀ x : M, ψ.Holds (Fin.snoc v0 x) S → ψ.Holds (Fin.snoc v0 (x + 1)) S :=
      fun x hx ↦ (hev (x + 1)).mpr fun hx1 B ↦ by
        have hxa : x ≤ a := le_trans (le_of_lt (ExpArith.lt_add_one x)) hx1
        have hφx : φ.Holds (Fin.snoc v x) S := hpull x hxa ((hev x).mp hx hxa)
        obtain ⟨y, hyd, hθy⟩ :=
          hd (x + 1) (ExpArith.lt_add_one_iff.mpr hx1) ((hiff _ S).mp (hstep x hφx))
        exact ⟨y, hyd, fun q _ ↦ hθy q⟩
    exact hpull a le_rfl ((hev a).mp (hIP1 ψ hψ v0 S hS hbase hst a) le_rfl)

end WeakArithmeticEquivalences
