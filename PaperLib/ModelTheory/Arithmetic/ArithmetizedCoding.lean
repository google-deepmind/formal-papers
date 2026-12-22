module

public import PaperLib.ModelTheory.Arithmetic.GodelCoding

import PaperLib.Computability.Primrec.NormalForm

/-!
# Arithmetized Coding, $\mathsf{PA}$-Provable Representability, and Parametric Diagonalization

This module upgrades `PaperLib.ModelTheory.Arithmetic.GodelCoding` from semantic (`ℕ`)
representability to $\mathsf{PA}$-provable representability across every model `M ⊨ peanoTheory`.
It proves Euclidean division, bijectivity of Cantor pairing `pairFormula`, functionality of Gödel's
$\beta$-function `betaFormula`, Bézout's identity, Euclid's lemma, the Chinese Remainder Theorem,
and Gödel's $\beta$-sequence-extension lemma inside every compatible model `M ⊨ peanoTheory`.
From these foundations it establishes $\mathsf{PA}$-provably total functional
$\Sigma_1$-representability of all primitive recursive functions (`Primrec`), strong
$\Sigma_1$-representability of primitive recursive and computable predicates (`PrimrecPred`,
`ComputablePred`), the $\mathsf{PA}$-provable 0-ary and parametric 1-ary Gödel–Carnap Diagonal
Lemmas (including $\Sigma_1$-preserving forms), and explicit provably functional formulas for
syntactic code operations.

## Main declarations

- `existsUnique_divMod_of_models_peanoTheory`, `existsUnique_pairFormula_of_models_peanoTheory`,
  `existsUnique_unpair_of_models_peanoTheory`, `existsUnique_betaFormula_of_models_peanoTheory`,
  `exists_betaFormula_base_of_models_peanoTheory`,
  `exists_betaFormula_extend_of_models_peanoTheory`: Euclidean division, Cantor pairing
  bijectivity, $\beta$-totality, and $\beta$-sequence extension in every `M ⊨ peanoTheory`.
- `IsProvablyFunctional`, `isProvablyFunctional_def`, `isProvablyFunctional_iff`,
  `IsProvablyFunctional.existsUnique`, `isProvablyFunctional_succ`, `not_isProvablyFunctional_top`,
  `exists_isOrderSigma1_provablyFunctional_of_natPrimrec`,
  `exists_isOrderSigma1_provablyFunctional_of_primrec`, `realize_provablyFunctional_natCast_iff`,
  `exists_isOrderSigma1_strong_of_primrecPred`, `exists_isOrderSigma1_strong_of_primrecRel`,
  `exists_isOrderSigma1_strong_of_computablePred`, `exists_isOrderSigma1_strong_of_computablePred₂`:
  provably functional $\Sigma_1$-representability of `Primrec` and strong representability.
- `substSecondNumeral`, `subSecondCode`, `diagSub1`, `exists_pa_diagonal_fixedPoint`,
  `exists_pa_diagonal_fixedPoint_isOrderSigma1`, `exists_pa_diagonal_fixedPoint₁`,
  `exists_pa_diagonal_fixedPoint₁_isOrderSigma1`: second-variable numeral substitution and
  $\mathsf{PA}$-provable 0-ary and parametric 1-ary Gödel–Carnap Diagonal Lemmas.
- `negCodeFormula`, `impCodeFormula`, `encodeNumeralFormula`, `subCodeFormula`:
  explicit $\Delta_0$ and $\Sigma_1$ provably functional formulas for syntactic code operations.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula

/-! ### 1. Arithmetic, Euclidean Division, Pairing, and $\beta$-Extension in `M ⊨ peanoTheory` -/

section RealizeSubstHelpers

private lemma fin_snoc_default1 {α : Type*} (x : α) : Fin.snoc (default : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl
private lemma fin_snoc_default2 {α : Type*} (x y : α) :
    Fin.snoc (Fin.snoc (default : Fin 0 → α) x) y = ![x, y] := by
  ext i; fin_cases i <;> rfl
private lemma fin_snoc_single {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl
private lemma fin_snoc_pair {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl
private lemma fin_snoc_triple {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl
private lemma unique_eq_of_existsUnique {α : Type*} {P : α → Prop}
    (h : ∃! x, P x) {a b : α} (ha : P a) (hb : P b) : a = b := by
  obtain ⟨_, _, hu⟩ := h; exact (hu a ha).trans (hu b hb).symm

variable {M : Type*} [Language.arithmetic.Structure M]

private lemma realize_bvar_M {n : ℕ} (xs : Fin n → M) (i : Fin n) :
    Term.realize (Sum.elim Empty.elim xs) (&i : Language.arithmetic.Term (Empty ⊕ Fin n)) =
      xs i := rfl
private lemma realize_all1_iff (φ : Language.arithmetic.BoundedFormula Empty 1) :
    (M ⊨ (∀' φ : Language.arithmetic.Sentence)) ↔ ∀ x : M, φ.Realize Empty.elim ![x] := by
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, hemp, fin_snoc_default1]
private lemma realize_all2_iff (φ : Language.arithmetic.BoundedFormula Empty 2) :
    (M ⊨ (∀' ∀' φ : Language.arithmetic.Sentence)) ↔
      ∀ x y : M, φ.Realize Empty.elim ![x, y] := by
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, hemp, fin_snoc_default2]
private lemma realize_subst1_M {n : ℕ} (φ : Language.arithmetic.BoundedFormula Empty 1)
    (t₀ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  ext k; fin_cases k; rfl
private lemma realize_subst2_M {n : ℕ} (φ : Language.arithmetic.BoundedFormula Empty 2)
    (t₀ t₁ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  ext k; fin_cases k <;> rfl
private lemma realize_subst3_M {n : ℕ} (φ : Language.arithmetic.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  ext k; fin_cases k <;> rfl

private lemma definable₁_of_boundedFormula {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) (u : Fin k → M) :
    (Set.univ : Set M).Definable₁ Language.arithmetic
      {x : M | φ.Realize Empty.elim (Fin.snoc u x)} := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
  let g : Fin (k + 1) → Language.arithmetic.Term (((Set.univ : Set M) ⊕ Fin 1) ⊕ Fin 0) :=
    Fin.snoc (fun i ↦ Term.var (.inl (.inl ⟨u i, Set.mem_univ _⟩))) (Term.var (.inl (.inr 0)))
  let ψ : Language.arithmetic.BoundedFormula ((Set.univ : Set M) ⊕ Fin 1) (k + 1) :=
    (φ.relabel (n := 0) Empty.elim).castLE (Nat.zero_add (k + 1)).le
  refine ⟨ψ.substBound g, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.Realize, realize_substBound, ψ,
    BoundedFormula.realize_castLE_of_eq (Nat.zero_add (k + 1)), BoundedFormula.realize_relabel]
  refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize φ) (Subsingleton.elim _ _) ?_)
  ext i; simp only [Function.comp_apply]
  rw [show Fin.cast (Nat.zero_add (k + 1)) (Fin.natAdd 0 i) = i from Fin.ext (Nat.zero_add i.val)]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [g]

end RealizeSubstHelpers

section PeanoModelCoding

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]

private lemma one_le_of_pos_M {x : M} (hx : 0 < x) : (1 : M) ≤ x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  simpa only [zero_add] using Order.add_one_le_iff.mpr hx

private lemma pos_of_ne_zero_M {x : M} (hx : x ≠ 0) : (0 : M) < x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  exact lt_of_le_of_ne zero_le hx.symm

private lemma le_mul_of_one_le_M {a b : M} (hb : 1 ≤ b) : a ≤ a * b := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hb zero_le

private lemma pa_induction {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 1))
    (u : Fin k → M) (h0 : φ.Realize Empty.elim (Fin.snoc u 0))
    (hstep : ∀ x : M, φ.Realize Empty.elim (Fin.snoc u x) →
      φ.Realize Empty.elim (Fin.snoc u (x + 1)))
    (x : M) : φ.Realize Empty.elim (Fin.snoc u x) := by
  have hind : M ⊨ inductionSentence φ :=
    Theory.realize_sentence_of_mem peanoTheory (inductionSentence_mem_peanoTheory φ)
  rw [realize_inductionSentence] at hind
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [hemp] at hind; exact hind u ⟨h0, hstep⟩ x

private lemma pa_exists_least {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 1))
    (u : Fin k → M) (hne : ∃ x : M, φ.Realize Empty.elim (Fin.snoc u x)) :
    ∃ m : M, φ.Realize Empty.elim (Fin.snoc u m) ∧
      ∀ x : M, φ.Realize Empty.elim (Fin.snoc u x) → m ≤ x :=
  definable₁_exists_least (definable₁_of_boundedFormula φ u) hne

private lemma pa_exists_greatest {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 1))
    (u : Fin k → M) (hne : ∃ x : M, φ.Realize Empty.elim (Fin.snoc u x))
    (hbdd : ∃ b : M, ∀ x : M, φ.Realize Empty.elim (Fin.snoc u x) → x ≤ b) :
    ∃ m : M, φ.Realize Empty.elim (Fin.snoc u m) ∧
      ∀ x : M, φ.Realize Empty.elim (Fin.snoc u x) → x ≤ m :=
  definable₁_exists_greatest_of_bddAbove (definable₁_of_boundedFormula φ u) hne hbdd

/-- **Euclidean Division in $\mathsf{PA}$**: in every compatible model `M ⊨ peanoTheory`, for all
`a b : M` with `0 < b`, there exist unique `q r : M` such that `a = q * b + r` and `r < b`. -/
theorem existsUnique_divMod_of_models_peanoTheory {a b : M} (hb : 0 < b) :
    ∃! qr : M × M, a = qr.1 * b + qr.2 ∧ qr.2 < b := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let φ : Language.arithmetic.BoundedFormula Empty 3 := ∃' (&0 =' (&3 * &1 + &2))
  have hφ : ∀ r : M, φ.Realize Empty.elim (Fin.snoc ![a, b] r) ↔ ∃ q : M, a = q * b + r :=
    fun _ ↦ by simp [φ]
  obtain ⟨r, hr, hr_min⟩ := pa_exists_least φ ![a, b] ⟨a, (hφ a).mpr ⟨0, by simp⟩⟩
  obtain ⟨q, hqr⟩ := (hφ r).mp hr
  have hrlt : r < b := by_contra fun hge ↦ by
    obtain ⟨r', hr'⟩ := exists_add_of_le (le_of_not_gt hge)
    exact not_lt_of_ge (hr_min r' ((hφ r').mpr ⟨q + 1, by rw [hqr, hr']; ring⟩))
      (by rw [hr', add_comm]; exact lt_add_of_pos_right r' hb)
  have hle_eq : ∀ {q₁ q₂ r₁ r₂ : M}, q₁ * b + r₁ = q₂ * b + r₂ → r₁ < b → q₁ < q₂ → False :=
    fun {q₁ q₂ r₁ r₂} heq hr₁ hlt ↦ not_le_of_gt hr₁ <| le_of_add_le_add_left <| calc
      q₁ * b + b = (q₁ + 1) * b := by ring
      _ ≤ q₂ * b := mul_le_mul_of_nonneg_right (Order.add_one_le_iff.mpr hlt) hb.le
      _ ≤ q₁ * b + r₁ := heq ▸ le_self_add
  refine ⟨(q, r), ⟨hqr, hrlt⟩, fun ⟨q', r'⟩ ⟨hqr', hr'lt⟩ ↦ ?_⟩
  have hq_eq : q' = q := (lt_trichotomy q' q).elim
    (fun h ↦ (hle_eq (hqr'.symm.trans hqr) hr'lt h).elim)
    (fun h ↦ h.elim id fun h' ↦ (hle_eq (hqr.symm.trans hqr') hrlt h').elim)
  subst hq_eq; exact Prod.ext rfl (add_left_cancel (hqr'.symm.trans hqr))

end PeanoModelCoding

section CompatiblePairing

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]

/-- Explicit semantic unfolding of `pairFormula` in any compatible linearly ordered semiring. -/
theorem realize_pairFormula_iff_of_models_peanoTheory (a b p : M) :
    pairFormula.Realize Empty.elim ![a, b, p] ↔
      (a < b ∧ p = b * b + a) ∨ (b ≤ a ∧ p = a * a + a + b) := by
  rw [pairFormula_def]
  simp only [BoundedFormula.realize_sup, BoundedFormula.realize_inf, Term.realize_lt,
    Term.realize_le, BoundedFormula.realize_bdEqual, realize_add, realize_mul, realize_bvar_M]; rfl

/-- `pairFormula` is total and functional in every compatible linearly ordered semiring. -/
theorem existsUnique_pairFormula_of_models_peanoTheory (a b : M) :
    ∃! p : M, pairFormula.Realize Empty.elim ![a, b, p] := by
  rcases lt_or_ge a b with hlt | hle
  · exact ⟨b * b + a, (realize_pairFormula_iff_of_models_peanoTheory a b _).mpr (Or.inl ⟨hlt, rfl⟩),
      fun p hp ↦ ((realize_pairFormula_iff_of_models_peanoTheory a b p).mp hp).elim
        (fun h ↦ h.2) (fun h ↦ absurd hlt (not_lt_of_ge h.1))⟩
  · exact ⟨a * a + a + b,
      (realize_pairFormula_iff_of_models_peanoTheory a b _).mpr (Or.inr ⟨hle, rfl⟩),
      fun p hp ↦ ((realize_pairFormula_iff_of_models_peanoTheory a b p).mp hp).elim
        (fun h ↦ absurd h.1 (not_lt_of_ge hle)) (fun h ↦ h.2)⟩

private lemma realize_betaFormula_M (c i r : M) :
    betaFormula.Realize Empty.elim ![c, i, r] ↔
      ∃ a ≤ c, ∃ b ≤ c, (pairFormula.Realize Empty.elim ![a, b, c] ∧
        r < (i + 1) * b + 1) ∧ ∃ q ≤ a, a = q * ((i + 1) * b + 1) + r := by
  rw [betaFormula_def]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M, Term.realize_lt,
    BoundedFormula.realize_bdEqual, realize_add, realize_mul, realize_one, realize_bvar_M]; rfl

end CompatiblePairing

section PeanoModelCodingCont

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]

/-- Both coordinates of a Cantor pair are bounded above by the pair in any `M ⊨ peanoTheory`. -/
theorem pairFormula_le_of_models_peanoTheory {a b p : M}
    (h : pairFormula.Realize Empty.elim ![a, b, p]) : a ≤ p ∧ b ≤ p := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rcases (realize_pairFormula_iff_of_models_peanoTheory a b p).mp h with ⟨hlt, rfl⟩ | ⟨_, rfl⟩
  · have hb1 : 1 ≤ b := one_le_of_pos_M (lt_of_le_of_lt zero_le hlt)
    exact ⟨le_add_self, (le_mul_of_one_le_M hb1).trans le_self_add⟩
  · exact ⟨le_add_self.trans le_self_add, le_add_self⟩

/-- Cantor pairing `pairFormula` is bijective in every compatible model `M ⊨ peanoTheory`, with
both coordinates bounded by `p`. -/
theorem existsUnique_unpair_of_models_peanoTheory (p : M) :
    ∃! ab : M × M, pairFormula.Realize Empty.elim ![ab.1, ab.2, p] ∧ ab.1 ≤ p ∧ ab.2 ≤ p := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let φ : Language.arithmetic.BoundedFormula Empty 2 :=
    Term.le (L := Language.arithmetic) (&1 * &1) (&0)
  have hφ : ∀ s : M, φ.Realize Empty.elim (Fin.snoc ![p] s) ↔ s * s ≤ p := fun _ ↦ by simp [φ]
  have hbdd : ∃ b : M, ∀ s : M, φ.Realize Empty.elim (Fin.snoc ![p] s) → s ≤ b :=
    ⟨p, fun s hs ↦ (eq_or_ne s 0).elim (fun h ↦ h ▸ zero_le) fun hne ↦
      (le_mul_of_one_le_M (one_le_of_pos_M (pos_of_ne_zero_M hne))).trans ((hφ s).mp hs)⟩
  obtain ⟨s, hs, hs_max⟩ := pa_exists_greatest φ ![p] ⟨0, (hφ 0).mpr (by simp)⟩ hbdd
  have hs_lt : p < (s + 1) * (s + 1) := by_contra fun hge ↦
    not_lt_of_ge (hs_max (s + 1) ((hφ (s + 1)).mpr (le_of_not_gt hge)))
      (lt_add_of_pos_right s zero_lt_one)
  obtain ⟨d, hd⟩ := exists_add_of_le ((hφ s).mp hs)
  have hex : ∃ ab : M × M, pairFormula.Realize Empty.elim ![ab.1, ab.2, p] := by
    rcases lt_or_ge d s with hds | hsd
    · exact ⟨(d, s), (realize_pairFormula_iff_of_models_peanoTheory d s p).mpr (Or.inl ⟨hds, hd⟩)⟩
    · obtain ⟨b, hb⟩ := exists_add_of_le hsd
      have h1 : s * s + s + b < s * s + s + (s + 1) := by
        rwa [← (show p = s * s + s + b by rw [hd, hb]; ring),
          ← (show (s + 1) * (s + 1) = s * s + s + (s + 1) by ring)]
      exact ⟨(s, b), (realize_pairFormula_iff_of_models_peanoTheory s b p).mpr
        (Or.inr ⟨Order.lt_add_one_iff.mp (lt_of_add_lt_add_left h1), by rw [hd, hb]; ring⟩)⟩
  obtain ⟨ab, hab⟩ := hex
  have hle := pairFormula_le_of_models_peanoTheory hab
  refine ⟨ab, ⟨hab, hle.1, hle.2⟩, fun ⟨a', b'⟩ ⟨hab', _, _⟩ ↦ ?_⟩
  have hbounds : ∀ {a b : M}, pairFormula.Realize Empty.elim ![a, b, p] →
      (max a b) * (max a b) ≤ p ∧ p < (max a b + 1) * (max a b + 1) := fun {a b} hp ↦ by
    rcases (realize_pairFormula_iff_of_models_peanoTheory a b p).mp hp with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · rw [max_eq_right h.le, show (b + 1) * (b + 1) = b * b + (b + (b + 1)) by ring]
      exact ⟨le_self_add, add_lt_add_of_le_of_lt le_rfl
        (h.trans (lt_add_of_pos_right b (add_pos_of_nonneg_of_pos zero_le zero_lt_one)))⟩
    · rw [max_eq_left h, show (a + 1) * (a + 1) = a * a + a + (a + 1) by ring]
      exact ⟨le_self_add.trans le_self_add,
        add_lt_add_of_le_of_lt le_rfl (Order.lt_add_one_iff.mpr h)⟩
  have hm_eq : max a' b' = max ab.1 ab.2 := by
    have hlt_abs : ∀ {u v : M}, u * u ≤ p → p < (u + 1) * (u + 1) →
        v * v ≤ p → u < v → False := fun {u v} _ hu hv huv ↦
      have h1 : u + 1 ≤ v := Order.add_one_le_iff.mpr huv
      lt_irrefl p (hu.trans_le ((mul_le_mul h1 h1 zero_le zero_le).trans hv))
    exact (lt_trichotomy (max a' b') (max ab.1 ab.2)).elim
      (fun h ↦ (hlt_abs (hbounds hab').1 (hbounds hab').2 (hbounds hab).1 h).elim)
      (fun h ↦ h.elim id fun h' ↦
        (hlt_abs (hbounds hab).1 (hbounds hab).2 (hbounds hab').1 h').elim)
  rcases (realize_pairFormula_iff_of_models_peanoTheory ab.1 ab.2 p).mp hab with
    ⟨h1, hp1⟩ | ⟨h1, hp1⟩ <;>
  rcases (realize_pairFormula_iff_of_models_peanoTheory a' b' p).mp hab' with
    ⟨h2, hp2⟩ | ⟨h2, hp2⟩
  · rw [max_eq_right h1.le, max_eq_right h2.le] at hm_eq; subst hm_eq
    exact Prod.ext (add_left_cancel (hp2.symm.trans hp1)) rfl
  · rw [max_eq_right h1.le, max_eq_left h2] at hm_eq
    have hle : a' * a' + a' ≤ ab.2 * ab.2 + ab.1 := le_self_add.trans (hp2.symm.trans hp1).le
    rw [hm_eq] at hle; exact absurd (le_of_add_le_add_left hle) (not_le_of_gt h1)
  · rw [max_eq_left h1, max_eq_right h2.le] at hm_eq
    have hle : ab.1 * ab.1 + ab.1 ≤ b' * b' + a' := le_self_add.trans (hp1.symm.trans hp2).le
    rw [← hm_eq] at hle; exact absurd (le_of_add_le_add_left hle) (not_le_of_gt h2)
  · rw [max_eq_left h1, max_eq_left h2] at hm_eq
    exact Prod.ext hm_eq (add_left_cancel ((by rwa [hm_eq] at hp2 : p = _).symm.trans hp1))

private lemma realize_betaFormula_of_div {a b c i q r : M}
    (hpair : pairFormula.Realize Empty.elim ![a, b, c]) (hr : r < (i + 1) * b + 1)
    (hdiv : a = q * ((i + 1) * b + 1) + r) :
    betaFormula.Realize Empty.elim ![c, i, r] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hle := pairFormula_le_of_models_peanoTheory hpair
  have hq_le : q ≤ a := by
    calc q = q * 1 := (mul_one q).symm
      _ ≤ q * ((i + 1) * b + 1) := mul_le_mul_of_nonneg_left le_add_self zero_le
      _ ≤ a := hdiv.symm ▸ le_self_add
  exact (realize_betaFormula_M c i r).mpr ⟨a, hle.1, b, hle.2, ⟨hpair, hr⟩, q, hq_le, hdiv⟩

/-- `betaFormula` is provably total and functional in every compatible model `M ⊨ peanoTheory`. -/
theorem existsUnique_betaFormula_of_models_peanoTheory (c i : M) :
    ∃! r : M, betaFormula.Realize Empty.elim ![c, i, r] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨⟨a, b⟩, ⟨hpair, _, _⟩, hunp_uniq⟩ := existsUnique_unpair_of_models_peanoTheory c
  obtain ⟨⟨q, r⟩, ⟨hdiv, hr_lt⟩, hdiv_uniq⟩ := existsUnique_divMod_of_models_peanoTheory (a := a)
    (add_pos_of_nonneg_of_pos zero_le zero_lt_one : (0 : M) < (i + 1) * b + 1)
  refine ⟨r, realize_betaFormula_of_div hpair hr_lt hdiv, fun r' hr' ↦ ?_⟩
  obtain ⟨a', ha'_le, b', hb'_le, ⟨hpair', hr'_lt⟩, q', _, hdiv'⟩ :=
    (realize_betaFormula_M c i r').mp hr'
  cases hunp_uniq (a', b') ⟨hpair', ha'_le, hb'_le⟩
  exact congrArg Prod.snd (hdiv_uniq (q', r') ⟨hdiv', hr'_lt⟩)

private lemma eq_one_of_dvd_one_M {d : M} (hd : d ∣ 1) : d = 1 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨k, hk⟩ := hd
  have hd1 : 1 ≤ d := one_le_of_pos_M (pos_of_ne_zero_M fun h0 ↦ by simp [h0] at hk)
  have hk1 : 1 ≤ k := one_le_of_pos_M (pos_of_ne_zero_M fun h0 ↦ by simp [h0] at hk)
  exact le_antisymm ((by simpa only [mul_one] using mul_le_mul_of_nonneg_left hk1 zero_le :
    d ≤ d * k).trans hk.symm.le) hd1

private lemma dvd_of_add_dvd_M {d a b : M} (h1 : d ∣ a) (h2 : d ∣ a + b) : d ∣ b := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨k₁, rfl⟩ := h1; obtain ⟨k₂, hk₂⟩ := h2
  rcases eq_or_ne d 0 with rfl | hd_ne
  · simp only [zero_mul, zero_add] at hk₂; exact ⟨0, by simp [hk₂]⟩
  · have hk_le : k₁ ≤ k₂ := by
      by_contra hlt
      exact not_lt_of_ge (hk₂ ▸ le_self_add : d * k₁ ≤ d * k₂)
        (mul_lt_mul_of_pos_left (lt_of_not_ge hlt) (pos_of_ne_zero_M hd_ne))
    obtain ⟨k, hk⟩ := exists_add_of_le hk_le
    exact ⟨k, add_left_cancel (a := d * k₁) (by rw [hk₂, hk, mul_add])⟩

private lemma bezout_of_models_peanoTheory {u v : M} (hu : 0 < u) (hv : 0 < v)
    (hcop : ∀ d : M, d ∣ u → d ∣ v → d = 1) : ∃ x y : M, x * u = y * v + 1 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let φ : Language.arithmetic.BoundedFormula Empty 3 :=
    Term.lt (L := Language.arithmetic) 0 (&2) ⊓
      ∃' ∃' (((&3 * &0) =' (&4 * &1 + &2)) ⊔ ((&4 * &1) =' (&3 * &0 + &2)))
  have hφ : ∀ z : M, φ.Realize Empty.elim (Fin.snoc ![u, v] z) ↔
      0 < z ∧ ∃ x y : M, x * u = y * v + z ∨ y * v = x * u + z := fun z ↦ by simp [φ]
  obtain ⟨z, hz, hz_min⟩ := pa_exists_least φ ![u, v] ⟨u, (hφ u).mpr ⟨hu, 1, 0, Or.inl (by simp)⟩⟩
  obtain ⟨hz_pos, x, y, hxy⟩ := (hφ z).mp hz
  have hz_dvd : ∀ {a b x' y' : M}, (x' * a = y' * b + z ∨ y' * b = x' * a + z) →
      (∀ r : M, 0 < r → (∃ x'' y'' : M, x'' * a = y'' * b + r ∨ y'' * b = x'' * a + r) → z ≤ r) →
      0 < a → z ∣ a := by
    intro a b x' y' hcomb hmin ha_pos
    obtain ⟨⟨q, r⟩, ⟨hdiv, hr_lt⟩, _⟩ := existsUnique_divMod_of_models_peanoTheory (a := a) hz_pos
    rcases eq_or_ne r 0 with rfl | hr_ne
    · exact ⟨q, by rw [hdiv, add_zero, mul_comm]⟩
    · exfalso
      refine not_lt_of_ge (hmin r (pos_of_ne_zero_M hr_ne) ?_) hr_lt
      rcases hcomb with h1 | h2
      · have hq_ne : q ≠ 0 := fun hq0 ↦ by
          rw [hq0, zero_mul, zero_add] at hdiv
          exact not_lt_of_ge (hdiv ▸ hmin a ha_pos ⟨1, 0, Or.inl (by simp)⟩) hr_lt
        have hx_ne : x' ≠ 0 := fun hx0 ↦ by
          rw [hx0, zero_mul] at h1
          exact (add_pos_of_nonneg_of_pos zero_le hz_pos).ne' h1.symm
        obtain ⟨k, hk⟩ := exists_add_of_le (one_le_of_pos_M
          (mul_pos (pos_of_ne_zero_M hq_ne) (pos_of_ne_zero_M hx_ne)))
        refine ⟨k, q * y', Or.inr (add_right_cancel (b := a) ?_)⟩
        calc (q * y') * b + a = q * (y' * b + z) + r := by rw [hdiv]; ring
          _ = (1 + k) * a + r := by rw [← h1, ← mul_assoc, hk]
          _ = (k * a + r) + a := by ring
      · exact ⟨q * x' + 1, q * y', Or.inl <| by
          calc (q * x' + 1) * a = q * (x' * a + z) + r := by rw [hdiv]; ring
            _ = (q * y') * b + r := by rw [← h2]; ring⟩
  have hz1 : z = 1 := hcop z
    (hz_dvd hxy (fun r hr hc ↦ hz_min r ((hφ r).mpr ⟨hr, hc⟩)) hu)
    (hz_dvd hxy.symm (fun r hr ⟨a, b, hc⟩ ↦ hz_min r ((hφ r).mpr ⟨hr, b, a, hc.symm⟩)) hv)
  subst hz1
  rcases hxy with h1 | h2
  · exact ⟨x, y, h1⟩
  · let m := x + y + 1
    obtain ⟨x', hx'⟩ := exists_add_of_le ((le_self_add.trans le_self_add : x ≤ m).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_of_pos_M hv) zero_le))
    obtain ⟨y', hy'⟩ := exists_add_of_le ((le_add_self.trans le_self_add : y ≤ m).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_of_pos_M hu) zero_le))
    refine ⟨x', y', add_right_cancel (b := x * u) ?_⟩
    calc x' * u + x * u = (x + x') * u := by ring
      _ = (y + y') * v := by rw [← hx', ← hy']; ring
      _ = (y' * v + 1) + x * u := by rw [add_mul, h2]; ring

private lemma dvd_of_dvd_mul_of_coprime_M {u v w : M} (hu : 0 < u) (hv : 0 < v)
    (hcop : ∀ d : M, d ∣ u → d ∣ v → d = 1) (hdvd : u ∣ v * w) : u ∣ w := by
  obtain ⟨x, y, hxy⟩ := bezout_of_models_peanoTheory hu hv hcop
  obtain ⟨k, hk⟩ := hdvd
  exact dvd_of_add_dvd_M (a := y * (v * w)) ⟨y * k, by rw [hk]; ring⟩
    ⟨x * w, by calc y * (v * w) + w = (y * v + 1) * w := by ring
      _ = u * (x * w) := by rw [← hxy]; ring⟩

private lemma crt_two_of_models_peanoTheory {m₁ m₂ : M} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hcop : ∀ d : M, d ∣ m₁ → d ∣ m₂ → d = 1) (r₁ r₂ : M) :
    ∃ a : M, (∃ q₁ : M, a = q₁ * m₁ + r₁) ∧ (∃ q₂ : M, a = q₂ * m₂ + r₂) := by
  obtain ⟨x, y, hxy⟩ := bezout_of_models_peanoTheory hm₁ hm₂ hcop
  obtain ⟨x', y', hxy'⟩ := bezout_of_models_peanoTheory hm₂ hm₁ fun d h2 h1 ↦ hcop d h1 h2
  exact ⟨r₂ * (x * m₁) + r₁ * (x' * m₂),
    ⟨r₂ * x + r₁ * y', by rw [hxy']; ring⟩, ⟨r₂ * y + r₁ * x', by rw [hxy]; ring⟩⟩

private lemma exists_common_multiple_of_models_peanoTheory (n : M) :
    ∃ d : M, 0 < d ∧ ∀ k : M, 0 < k → k ≤ n → k ∣ d := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  let φ : Language.arithmetic.BoundedFormula Empty 1 :=
    ∃' (Term.lt (L := Language.arithmetic) 0 (&1) ⊓
      bdAllLe (&0) (Term.lt (L := Language.arithmetic) 0 (&2) ⟹ ∃' (&1 =' (&2 * &3))))
  have hφ : ∀ m : M, φ.Realize Empty.elim (Fin.snoc ![] m) ↔
      ∃ d : M, 0 < d ∧ ∀ k ≤ m, 0 < k → k ∣ d := fun m ↦ by
    simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_bdAllLe,
      BoundedFormula.realize_imp, Term.realize_lt, BoundedFormula.realize_bdEqual, realize_zero,
      realize_mul, realize_bvar_M]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦
      forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ Iff.rfl
  obtain ⟨d, hd, hdiv⟩ := (hφ n).mp <| pa_induction φ ![]
    ((hφ 0).mpr ⟨1, zero_lt_one, fun _ hk0 hk ↦
      absurd (le_antisymm hk0 zero_le ▸ hk) (lt_irrefl 0)⟩)
    (fun m hm ↦ by
      obtain ⟨d, hd, hdiv⟩ := (hφ m).mp hm
      refine (hφ (m + 1)).mpr
        ⟨d * (m + 1), mul_pos hd (add_pos_of_nonneg_of_pos zero_le zero_lt_one), fun k hk hkp ↦ ?_⟩
      rcases lt_or_eq_of_le hk with hlt | rfl
      · exact dvd_mul_of_dvd_left (hdiv k (Order.lt_add_one_iff.mp hlt) hkp) _
      · exact dvd_mul_left _ _) n
  exact ⟨d, hd, fun k hk hkn ↦ hdiv k hkn hk⟩

private lemma coprime_beta_moduli_M {b n i j : M}
    (hb : ∀ k : M, 0 < k → k ≤ n → k ∣ b) (hij : i < j) (hj : j ≤ n) :
    ∀ p : M, p ∣ (i + 1) * b + 1 → p ∣ (j + 1) * b + 1 → p = 1 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  intro p hpi hpj
  obtain ⟨d, hd⟩ := exists_add_of_le hij.le
  have hd_pos : 0 < d := pos_of_ne_zero_M fun h0 ↦ by rw [h0, add_zero] at hd; exact hij.ne hd.symm
  have hd_dvd_b : d ∣ b := hb d hd_pos ((le_add_self.trans hd.symm.le).trans hj)
  have hp_dvd_db : p ∣ d * b :=
    dvd_of_add_dvd_M hpi ((show (j + 1) * b + 1 = ((i + 1) * b + 1) + d * b by rw [hd]; ring) ▸ hpj)
  have hp_pos : 0 < p := pos_of_ne_zero_M fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hpi
    exact (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne' hpi
  rcases eq_or_ne b 0 with rfl | hb_ne
  · simp only [mul_zero, zero_add] at hpi; exact eq_one_of_dvd_one_M hpi
  · have hcop_pb : ∀ q : M, q ∣ p → q ∣ b → q = 1 := fun q hqp hqb ↦
      eq_one_of_dvd_one_M (dvd_of_add_dvd_M (dvd_mul_of_dvd_right hqb _) (dvd_trans hqp hpi))
    exact hcop_pb p dvd_rfl <| dvd_trans
      (dvd_of_dvd_mul_of_coprime_M hp_pos (pos_of_ne_zero_M hb_ne) hcop_pb
        (mul_comm d b ▸ hp_dvd_db)) hd_dvd_b

/-- Base case of Gödel's $\beta$-sequence construction in every compatible model `M ⊨ peanoTheory`:
any element `v₀ : M` is realized at index `0` by some sequence code `c : M`. -/
theorem exists_betaFormula_base_of_models_peanoTheory (v₀ : M) :
    ∃ c : M, betaFormula.Realize Empty.elim ![c, 0, v₀] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨c, hc, _⟩ := existsUnique_pairFormula_of_models_peanoTheory v₀ v₀
  exact ⟨c, realize_betaFormula_of_div hc (q := 0)
    (by rw [zero_add, one_mul]; exact lt_add_of_pos_right v₀ zero_lt_one) (by ring)⟩

/-- **Gödel's $\beta$-Sequence-Extension Lemma in $\mathsf{PA}$**: in every compatible model
`M ⊨ peanoTheory`, any sequence code `c : M` can be extended at index `n : M` to take value
`val : M` while preserving all entries at indices `i < n`. -/
theorem exists_betaFormula_extend_of_models_peanoTheory (c n val : M) :
    ∃ c' : M,
      (∀ i < n, ∀ r : M,
        betaFormula.Realize Empty.elim ![c', i, r] ↔ betaFormula.Realize Empty.elim ![c, i, r]) ∧
      betaFormula.Realize Empty.elim ![c', n, val] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨⟨a₀, b₀⟩, ⟨_, _, _⟩, hunp₀_uniq⟩ := existsUnique_unpair_of_models_peanoTheory c
  let B : M := a₀ + val + n + 1
  have hB_pos : 0 < B := add_pos_of_nonneg_of_pos zero_le zero_lt_one
  obtain ⟨b, hb_pos, hb_dvd⟩ := exists_common_multiple_of_models_peanoTheory B
  have hB_le_b : B ≤ b := by
    obtain ⟨q, hq⟩ := hb_dvd B hB_pos le_rfl
    have hq1 : 1 ≤ q := one_le_of_pos_M (pos_of_ne_zero_M fun h0 ↦ by
      rw [h0, mul_zero] at hq; exact hb_pos.ne' hq)
    exact (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hq1 zero_le : B ≤ B * q).trans
      hq.symm.le
  have hlt_m : ∀ {x : M} (i : M), x < B → x < (i + 1) * b + 1 := fun {x} i hx ↦ by
    calc x < B := hx
      _ ≤ b := hB_le_b
      _ = 1 * b := (one_mul b).symm
      _ ≤ (i + 1) * b := mul_le_mul_of_nonneg_right le_add_self zero_le
      _ < (i + 1) * b + 1 := lt_add_of_pos_right _ zero_lt_one
  have hb_dvd_n : ∀ k : M, 0 < k → k ≤ n → k ∣ b := fun k hk hkn ↦
    hb_dvd k hk (hkn.trans (le_add_self.trans le_self_add))
  have hr_lt_m : ∀ i r : M, betaFormula.Realize Empty.elim ![c, i, r] → r < (i + 1) * b + 1 := by
    intro i r hr
    obtain ⟨a', ha', b', hb', ⟨hpair', _⟩, q', _, hdiv'⟩ := (realize_betaFormula_M c i r).mp hr
    cases hunp₀_uniq (a', b') ⟨hpair', ha', hb'⟩
    exact hlt_m i ((hdiv'.symm ▸ le_add_self : r ≤ a₀).trans_lt
      ((le_self_add.trans le_self_add : a₀ ≤ a₀ + val + n).trans_lt
        (lt_add_of_pos_right _ zero_lt_one)))
  let φ : Language.arithmetic.BoundedFormula Empty 4 :=
    Term.le (L := Language.arithmetic) (&3) (&1) ⟹
      ∃' ∃' (Term.lt (L := Language.arithmetic) 0 (&5) ⊓
        bdAllLt (&3) (∃' (&5 =' (((&6 + 1) * &2 + 1) * &7))) ⊓
        bdAllLe (&1) (Term.le (L := Language.arithmetic) (&3) (&6) ⟹
          ∀' ((∃' (&5 =' (&7 * &8))) ⟹
            (∃' ((((&6 + 1) * &2 + 1) =' (&7 * &8)))) ⟹ (&7 =' 1))) ⊓
        bdAllLt (&3) (∀' (betaFormula.substBound ![&0, &6, &7] ⟹
          ∃' (&4 =' (&8 * ((&6 + 1) * &2 + 1) + &7)))))
  have hφ : ∀ k : M, φ.Realize Empty.elim (Fin.snoc ![c, n, b] k) ↔
      k ≤ n → ∃ a P : M, 0 < P ∧ (∀ i < k, (i + 1) * b + 1 ∣ P) ∧
        (∀ i ≤ n, k ≤ i → ∀ p : M, p ∣ P → p ∣ (i + 1) * b + 1 → p = 1) ∧
        (∀ i < k, ∀ r : M, betaFormula.Realize Empty.elim ![c, i, r] →
          ∃ q : M, a = q * ((i + 1) * b + 1) + r) := fun k ↦ by
    simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_bdAllLt,
      realize_bdAllLe, BoundedFormula.realize_all, BoundedFormula.realize_imp, Term.realize_lt,
      Term.realize_le, BoundedFormula.realize_bdEqual, realize_subst3_M, realize_zero, realize_one,
      realize_add, realize_mul, realize_bvar_M]
    refine imp_congr_right fun _ ↦
      ⟨fun ⟨a, P, ⟨⟨⟨hP, hd⟩, hc⟩, hr⟩⟩ ↦ ⟨a, P, hP, hd, hc, hr⟩,
       fun ⟨a, P, hP, hd, hc, hr⟩ ↦ ⟨a, P, ⟨⟨⟨hP, hd⟩, hc⟩, hr⟩⟩⟩
  have hbase : φ.Realize Empty.elim (Fin.snoc ![c, n, b] 0) := (hφ 0).mpr fun _ ↦
    ⟨0, 1, zero_lt_one, fun _ hi ↦ absurd hi (not_lt_of_ge zero_le),
      fun _ _ _ _ hp1 _ ↦ eq_one_of_dvd_one_M hp1, fun _ hi ↦ absurd hi (not_lt_of_ge zero_le)⟩
  have hstep : ∀ k : M, φ.Realize Empty.elim (Fin.snoc ![c, n, b] k) →
      φ.Realize Empty.elim (Fin.snoc ![c, n, b] (k + 1)) := fun k hk ↦ (hφ (k + 1)).mpr fun hk1 ↦ by
    have hkn : k < n := Order.add_one_le_iff.mp hk1
    obtain ⟨a, P, hP, hdiv, hcop, hrem⟩ := (hφ k).mp hk hkn.le
    let m : M := (k + 1) * b + 1
    have hm_pos : 0 < m := add_pos_of_nonneg_of_pos zero_le zero_lt_one
    obtain ⟨rk, _, hrk_uniq⟩ := existsUnique_betaFormula_of_models_peanoTheory c k
    obtain ⟨a', ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ :=
      crt_two_of_models_peanoTheory hP hm_pos (hcop k hkn.le le_rfl) a rk
    refine ⟨a', P * m, mul_pos hP hm_pos, fun i hik ↦ ?_, fun i hin hki p hpPm hpmi ↦ ?_,
      fun i hik r hr ↦ ?_⟩
    · rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hik) with hlt | rfl
      · exact dvd_mul_of_dvd_left (hdiv i hlt) m
      · exact dvd_mul_left m P
    · have hki_lt : k < i := Order.add_one_le_iff.mp hki
      have hp_pos : 0 < p := pos_of_ne_zero_M fun h0 ↦ by
        rw [h0, zero_dvd_iff] at hpmi; exact (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne' hpmi
      exact hcop i hin hki_lt.le p (dvd_of_dvd_mul_of_coprime_M hp_pos hm_pos
        (fun q hqp hqm ↦ coprime_beta_moduli_M hb_dvd_n hki_lt hin q hqm (dvd_trans hqp hpmi))
        (mul_comm P m ▸ hpPm)) hpmi
    · rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hik) with hlt | rfl
      · obtain ⟨q, hq⟩ := hrem i hlt r hr; obtain ⟨t, ht⟩ := hdiv i hlt
        exact ⟨q₁ * t + q, by rw [hq₁, ht, hq]; ring⟩
      · exact ⟨q₂, hrk_uniq r hr ▸ hq₂⟩
  obtain ⟨a, P, hP, hdiv, hcop, hrem⟩ :=
    (hφ n).mp (pa_induction φ ![c, n, b] hbase hstep n) le_rfl
  obtain ⟨a', ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := crt_two_of_models_peanoTheory hP
    (add_pos_of_nonneg_of_pos zero_le zero_lt_one) (hcop n le_rfl le_rfl) a val
  obtain ⟨c', hc', _⟩ := existsUnique_pairFormula_of_models_peanoTheory a' b
  refine ⟨c', fun i hin r ↦ ?_, realize_betaFormula_of_div hc'
    (hlt_m n ((le_add_self.trans le_self_add : val ≤ a₀ + val + n).trans_lt
      (lt_add_of_pos_right _ zero_lt_one))) hq₂⟩
  obtain ⟨rc, hrc, _⟩ := existsUnique_betaFormula_of_models_peanoTheory c i
  obtain ⟨q, hq⟩ := hrem i hin rc hrc; obtain ⟨t, ht⟩ := hdiv i hin
  have hrc' : betaFormula.Realize Empty.elim ![c', i, rc] :=
    realize_betaFormula_of_div hc' (hr_lt_m i rc hrc) (q := q₁ * t + q) (by rw [hq₁, ht, hq]; ring)
  exact ⟨fun hr' ↦ unique_eq_of_existsUnique (existsUnique_betaFormula_of_models_peanoTheory c' i)
      hr' hrc' ▸ hrc,
    fun hrc_r ↦ unique_eq_of_existsUnique (existsUnique_betaFormula_of_models_peanoTheory c i)
      hrc_r hrc ▸ hrc'⟩

end PeanoModelCodingCont

/-! ### 2. $\mathsf{PA}$-Provably Functional $\Sigma_1$-Representability -/

section ProvablyFunctional

private lemma peanoTheory_models_of_compatible {σ : Language.arithmetic.Sentence}
    (h : ∀ (M : Type) [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
      [M ⊨ peanoTheory], M ⊨ σ) :
    peanoTheory ⊨ᵇ σ := by
  rw [Theory.models_sentence_iff]; intro M
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  exact h M

private lemma realize_functionalSentence_iff {M : Type*} [Language.arithmetic.Structure M]
    (φ : Language.arithmetic.BoundedFormula Empty 2) :
    (M ⊨ (∀' ∃' (φ ⊓ ∀' (φ.substBound ![&0, &2] ⟹ (&2 =' &1))) : Language.arithmetic.Sentence)) ↔
      ∀ x : M, ∃! y : M, φ.Realize Empty.elim ![x, y] := by
  rw [realize_all1_iff]
  simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_subst2_M, realize_bvar_M]
  refine forall_congr' fun x ↦ exists_congr fun y ↦ ?_
  have hxy : Fin.snoc ![x] y = ![x, y] := by ext i; fin_cases i <;> rfl
  rw [hxy]; exact and_congr Iff.rfl (forall_congr' fun _ ↦ Iff.rfl)

/-- A binary `Language.arithmetic`-formula `φ` is *provably functional* in `peanoTheory` if
$\mathsf{PA}$ semantically entails $\forall x\,\exists! y\,\varphi(x, y)$. -/
def IsProvablyFunctional (φ : Language.arithmetic.BoundedFormula Empty 2) : Prop :=
  peanoTheory ⊨ᵇ ∀' ∃' (φ ⊓ ∀' (φ.substBound ![&0, &2] ⟹ (&2 =' &1)))

/-- Definitional equation unfolding `IsProvablyFunctional`. -/
theorem isProvablyFunctional_def (φ : Language.arithmetic.BoundedFormula Empty 2) :
    IsProvablyFunctional φ =
      (peanoTheory ⊨ᵇ ∀' ∃' (φ ⊓ ∀' (φ.substBound ![&0, &2] ⟹ (&2 =' &1)))) := rfl

/-- Semantic characterization of `IsProvablyFunctional` across all models of `peanoTheory`. -/
theorem isProvablyFunctional_iff {φ : Language.arithmetic.BoundedFormula Empty 2} :
    IsProvablyFunctional φ ↔
      ∀ (M : Type) [Language.arithmetic.Structure M] [Nonempty M] [M ⊨ peanoTheory],
        ∀ x : M, ∃! y : M, φ.Realize Empty.elim ![x, y] := by
  rw [isProvablyFunctional_def, Theory.models_sentence_iff]
  exact ⟨fun h M _ _ _ ↦ (realize_functionalSentence_iff φ).mp (h (Theory.ModelType.of _ M)),
    fun h M ↦ (realize_functionalSentence_iff φ).mpr (h M)⟩

/-- Universe-polymorphic elimination of `IsProvablyFunctional`: in any model `M ⊨ peanoTheory`
(in any universe), every `x : M` has a unique `y : M` realizing `φ`. -/
theorem IsProvablyFunctional.existsUnique {φ : Language.arithmetic.BoundedFormula Empty 2}
    (hφ : IsProvablyFunctional φ) {M : Type*} [Language.arithmetic.Structure M] [M ⊨ peanoTheory]
    (x : M) : ∃! y : M, φ.Realize Empty.elim ![x, y] := by
  have : Nonempty M := ⟨@Zero.zero M (zeroOfStructure M)⟩
  exact (realize_functionalSentence_iff φ).mp (hφ.realize_sentence M) x

private lemma isProvablyFunctional_of_compatible {φ : Language.arithmetic.BoundedFormula Empty 2}
    (h : ∀ (M : Type) [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
      [M ⊨ peanoTheory], ∀ x : M, ∃! y : M, φ.Realize Empty.elim ![x, y]) :
    IsProvablyFunctional φ :=
  peanoTheory_models_of_compatible fun M _ _ _ _ ↦ (realize_functionalSentence_iff φ).mpr (h M)

private lemma iff_eq_of_isProvablyFunctional {f : ℕ → ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty 2}
    (hfun : IsProvablyFunctional φ) (h : ∀ x : ℕ, φ.Realize Empty.elim ![x, f x]) :
    ∀ x y : ℕ, φ.Realize Empty.elim ![x, y] ↔ f x = y := fun x _ ↦
  ⟨fun hy ↦ unique_eq_of_existsUnique (hfun.existsUnique (M := ℕ) x) (h x) hy, fun heq ↦ heq ▸ h x⟩

/-- The successor graph `&1 =' (&0 + 1)` is provably functional in `peanoTheory`. -/
theorem isProvablyFunctional_succ :
    IsProvablyFunctional ((&1 =' (&0 + 1)) : Language.arithmetic.BoundedFormula Empty 2) :=
  isProvablyFunctional_of_compatible fun M _ _ _ _ x ↦
    ⟨x + 1, by simp, fun y hy ↦ by simpa using hy⟩

/-- The tautology `⊤` is not provably functional in `peanoTheory`, since `0 ≠ 1` in `ℕ` both
satisfy `⊤`. -/
theorem not_isProvablyFunctional_top :
    ¬ IsProvablyFunctional (⊤ : Language.arithmetic.BoundedFormula Empty 2) := fun h ↦
  zero_ne_one (unique_eq_of_existsUnique (h.existsUnique (M := ℕ) 0) (by simp) (by simp))

/-- In any compatible model `M ⊨ peanoTheory`, a provably functional `IsOrderSigma1` graph formula
for `f : ℕ → ℕ` evaluates at standard numerals `n : ℕ` to the unique standard numeral `(f n : M)`.
-/
theorem realize_provablyFunctional_natCast_iff {f : ℕ → ℕ}
    {φ : Language.arithmetic.BoundedFormula Empty 2}
    (hφ_s1 : φ.IsOrderSigma1) (hφ_fun : IsProvablyFunctional φ)
    (hφ_nat : ∀ n y : ℕ, φ.Realize Empty.elim ![n, y] ↔ f n = y)
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    (n : ℕ) (y : M) :
    φ.Realize Empty.elim ![(n : M), y] ↔ y = (f n : M) := by
  have hM : φ.Realize Empty.elim ![(n : M), (f n : M)] := by
    have h := realize_isOrderSigma1_of_nat (M := M) hφ_s1 ((hφ_nat n (f n)).mpr rfl)
    have he1 : standardEmbedding M ∘ Empty.elim = Empty.elim := funext fun e ↦ e.elim
    have he2 : standardEmbedding M ∘ ![n, f n] = ![(n : M), (f n : M)] := by
      ext i; fin_cases i <;> simp
    rwa [he1, he2] at h
  exact ⟨fun hy ↦ unique_eq_of_existsUnique (hφ_fun.existsUnique (M := M) (n : M)) hy hM,
    fun hy ↦ hy ▸ hM⟩

private lemma isOrderDelta0_term_le_M {k : ℕ}
    (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) : (t₁.le t₂).IsOrderDelta0 :=
  (BoundedFormula.IsAtomic.rel _ _).isOrderDelta0

private lemma isOrderDelta0_bdEqual_M {k : ℕ}
    (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) : (t₁.bdEqual t₂).IsOrderDelta0 :=
  (BoundedFormula.IsAtomic.equal t₁ t₂).isOrderDelta0

private lemma exists_isOrderSigma1_provablyFunctional_prec {f g : ℕ → ℕ}
    {φf φg : Language.arithmetic.BoundedFormula Empty 2}
    (hφf_s1 : φf.IsOrderSigma1) (hφf_fun : IsProvablyFunctional φf)
    (hφf : ∀ x y : ℕ, φf.Realize Empty.elim ![x, y] ↔ f x = y)
    (hφg_s1 : φg.IsOrderSigma1) (hφg_fun : IsProvablyFunctional φg)
    (hφg : ∀ x y : ℕ, φg.Realize Empty.elim ![x, y] ↔ g x = y) :
    ∃ φ : Language.arithmetic.BoundedFormula Empty 2, φ.IsOrderSigma1 ∧
      IsProvablyFunctional φ ∧
      ∀ p y : ℕ, φ.Realize Empty.elim ![p, y] ↔
        Nat.unpaired (fun z n ↦ n.rec (f z) fun k ih ↦ g (Nat.pair z (Nat.pair k ih))) p = y := by
  let stepBody : Language.arithmetic.BoundedFormula Empty 6 :=
    ∃' ∃' ∃' ∃' (betaFormula.substBound ![&4, &5, &6] ⊓ pairFormula.substBound ![&5, &6, &7] ⊓
      pairFormula.substBound ![&2, &7, &8] ⊓ φg.substBound ![&8, &9] ⊓
      betaFormula.substBound ![&4, &5 + 1, &9])
  let φ : Language.arithmetic.BoundedFormula Empty 2 :=
    bdExLe (&0) (bdExLe (&0) (pairFormula.substBound ![&2, &3, &0] ⊓
      ∃' ((∃' (φf.substBound ![&2, &5] ⊓ betaFormula.substBound ![&4, 0, &5])) ⊓
        bdAllLe (&3) (Term.le (L := Language.arithmetic) (&3) (&5) ⊔ stepBody) ⊓
        betaFormula.substBound ![&4, &3, &1])))
  have hstep_s1 : stepBody.IsOrderSigma1 :=
    (((((isOrderDelta0_betaFormula.substBound _).isOrderSigma1.inf
      (isOrderDelta0_pairFormula.substBound _).isOrderSigma1).inf
      (isOrderDelta0_pairFormula.substBound _).isOrderSigma1).inf
      (hφg_s1.substBound _)).inf (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).ex.ex.ex.ex
  have hφ_s1 : φ.IsOrderSigma1 :=
    .bdExLe _ (.bdExLe _ ((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
      ((((hφf_s1.substBound _).inf (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).ex.inf
        (.bdAllLe _ ((isOrderDelta0_term_le_M _ _).isOrderSigma1.sup hstep_s1))).inf
        (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).ex))
  have hφ_fun : IsProvablyFunctional φ := isProvablyFunctional_of_compatible fun M _ _ _ _ p ↦ by
    obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
    have hbeta := existsUnique_betaFormula_of_models_peanoTheory (M := M)
    have hpair := existsUnique_pairFormula_of_models_peanoTheory (M := M)
    obtain ⟨⟨z, n⟩, ⟨hpair_zn, hz_le, hn_le⟩, hunp_uniq⟩ :=
      existsUnique_unpair_of_models_peanoTheory p
    let Step (z' c' i : M) : Prop := ∃ prev inner arg next : M,
      betaFormula.Realize Empty.elim ![c', i, prev] ∧
      pairFormula.Realize Empty.elim ![i, prev, inner] ∧
      pairFormula.Realize Empty.elim ![z', inner, arg] ∧
      φg.Realize Empty.elim ![arg, next] ∧ betaFormula.Realize Empty.elim ![c', i + 1, next]
    let stepCode : Language.arithmetic.BoundedFormula Empty 4 :=
      ∃' ∃' ∃' ∃' (betaFormula.substBound ![&2, &3, &4] ⊓ pairFormula.substBound ![&3, &4, &5] ⊓
        pairFormula.substBound ![&0, &5, &6] ⊓ φg.substBound ![&6, &7] ⊓
        betaFormula.substBound ![&2, &3 + 1, &7])
    let exF : Language.arithmetic.BoundedFormula Empty 2 :=
      ∃' ((∃' (φf.substBound ![&0, &3] ⊓ betaFormula.substBound ![&2, 0, &3])) ⊓
        bdAllLt (&1) stepCode)
    have hexF : ∀ k : M, exF.Realize Empty.elim (Fin.snoc ![z] k) ↔
        ∃ c : M, (∃ v₀ : M, φf.Realize Empty.elim ![z, v₀] ∧
            betaFormula.Realize Empty.elim ![c, 0, v₀]) ∧ ∀ i < k, Step z c i := fun k ↦ by
      simp only [exF, stepCode, Step, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
        realize_bdAllLt, realize_subst2_M, realize_subst3_M, realize_zero, realize_one,
        realize_add, realize_bvar_M]
      exact exists_congr fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦ imp_congr_right
        fun _ ↦ ⟨fun ⟨a, b, c, d, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩ ↦ ⟨a, b, c, d, h1, h2, h3, h4, h5⟩,
          fun ⟨a, b, c, d, h1, h2, h3, h4, h5⟩ ↦ ⟨a, b, c, d, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩⟩
    have hex_base : exF.Realize Empty.elim (Fin.snoc ![z] 0) := (hexF 0).mpr <| by
      obtain ⟨v₀, hv₀, _⟩ := hφf_fun.existsUnique (M := M) z
      obtain ⟨c, hc⟩ := exists_betaFormula_base_of_models_peanoTheory v₀
      exact ⟨c, ⟨v₀, hv₀, hc⟩, fun _ hi ↦ absurd hi (not_lt_of_ge zero_le)⟩
    have hex_step : ∀ k : M, exF.Realize Empty.elim (Fin.snoc ![z] k) →
        exF.Realize Empty.elim (Fin.snoc ![z] (k + 1)) := fun k hk ↦ (hexF (k + 1)).mpr <| by
      obtain ⟨c, ⟨v₀, hv₀, hb0⟩, hst⟩ := (hexF k).mp hk
      obtain ⟨prev, hprev, _⟩ := hbeta c k; obtain ⟨inner, hinner, _⟩ := hpair k prev
      obtain ⟨arg, harg, _⟩ := hpair z inner
      obtain ⟨next, hnext, _⟩ := hφg_fun.existsUnique (M := M) arg
      obtain ⟨c', hc'_pre, hc'_at⟩ :=
        exists_betaFormula_extend_of_models_peanoTheory c (k + 1) next
      refine ⟨c', ⟨v₀, hv₀,
          (hc'_pre 0 (add_pos_of_nonneg_of_pos zero_le zero_lt_one) v₀).mpr hb0⟩, fun i hik ↦ ?_⟩
      rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hik) with hlt | rfl
      · obtain ⟨pr, inn, ar, nx, h1, h2, h3, h4, h5⟩ := hst i hlt
        exact ⟨pr, inn, ar, nx,
          (hc'_pre i (hlt.trans (lt_add_of_pos_right k zero_lt_one)) pr).mpr h1,
          h2, h3, h4, (hc'_pre (i + 1) (add_lt_add_of_lt_of_le hlt le_rfl) nx).mpr h5⟩
      · exact ⟨prev, inner, arg, next,
          (hc'_pre i (lt_add_of_pos_right i zero_lt_one) prev).mpr hprev,
          hinner, harg, hnext, hc'_at⟩
    obtain ⟨c, ⟨v₀, hv₀, hb0⟩, hst⟩ := (hexF n).mp (pa_induction exF ![z] hex_base hex_step n)
    obtain ⟨y, hy, _⟩ := hbeta c n
    have hφ_real : ∀ y' : M, φ.Realize Empty.elim ![p, y'] ↔
        ∃ z' ≤ p, ∃ n' ≤ p, pairFormula.Realize Empty.elim ![z', n', p] ∧
          ∃ c' : M, ((∃ v₀' : M, φf.Realize Empty.elim ![z', v₀'] ∧
              betaFormula.Realize Empty.elim ![c', 0, v₀']) ∧
            (∀ i ≤ n', n' ≤ i ∨ Step z' c' i)) ∧
            betaFormula.Realize Empty.elim ![c', n', y'] := fun y' ↦ by
      simp only [φ, stepBody, Step, realize_bdExLe, BoundedFormula.realize_inf,
        BoundedFormula.realize_ex, realize_bdAllLe, BoundedFormula.realize_sup, Term.realize_le,
        realize_subst3_M, realize_subst2_M, realize_zero, realize_one, realize_add, realize_bvar_M]
      exact exists_congr fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦
        and_congr_left fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦ imp_congr_right
          fun _ ↦ or_congr_right
            ⟨fun ⟨a, b, c, d, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩ ↦ ⟨a, b, c, d, h1, h2, h3, h4, h5⟩,
             fun ⟨a, b, c, d, h1, h2, h3, h4, h5⟩ ↦ ⟨a, b, c, d, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩⟩
    refine ⟨y, (hφ_real y).mpr ⟨z, hz_le, n, hn_le, hpair_zn, c,
        ⟨⟨v₀, hv₀, hb0⟩, fun i _ ↦ (lt_or_ge i n).elim (Or.inr ∘ hst i) Or.inl⟩, hy⟩,
      fun y' hy' ↦ ?_⟩
    obtain ⟨z', hz', n', hn', hpair', c', ⟨⟨v₀', hv₀', hb0'⟩, hst'⟩, hy'_beta⟩ :=
      (hφ_real y').mp hy'
    cases hunp_uniq (z', n') ⟨hpair', hz', hn'⟩
    let eqF : Language.arithmetic.BoundedFormula Empty 4 :=
      Term.le (L := Language.arithmetic) (&3) (&2) ⟹
        ∀' (betaFormula.substBound ![&0, &3, &4] ⇔ betaFormula.substBound ![&1, &3, &4])
    have heqF : ∀ k : M, eqF.Realize Empty.elim (Fin.snoc ![c, c', n] k) ↔
        k ≤ n → ∀ r : M, betaFormula.Realize Empty.elim ![c, k, r] ↔
          betaFormula.Realize Empty.elim ![c', k, r] := fun k ↦ by
      simp only [eqF, BoundedFormula.realize_imp, Term.realize_le, BoundedFormula.realize_all,
        BoundedFormula.realize_iff, realize_subst3_M, realize_bvar_M]; rfl
    have heq_base : eqF.Realize Empty.elim (Fin.snoc ![c, c', n] 0) := (heqF 0).mpr fun _ r ↦ by
      rw [unique_eq_of_existsUnique (hφf_fun.existsUnique (M := M) z) hv₀' hv₀] at hb0'
      exact ⟨fun h ↦ unique_eq_of_existsUnique (hbeta c 0) h hb0 ▸ hb0',
        fun h ↦ unique_eq_of_existsUnique (hbeta c' 0) h hb0' ▸ hb0⟩
    have heq_step : ∀ k : M, eqF.Realize Empty.elim (Fin.snoc ![c, c', n] k) →
        eqF.Realize Empty.elim (Fin.snoc ![c, c', n] (k + 1)) := fun k hk ↦ (heqF (k + 1)).mpr <| by
      intro hk1_le r
      have hkn : k < n := Order.add_one_le_iff.mp hk1_le
      obtain ⟨pr, inn, ar, nx, h1, h2, h3, h4, h5⟩ := hst k hkn
      rcases hst' k hkn.le with hge | ⟨pr', inn', ar', nx', h1', h2', h3', h4', h5'⟩
      · exact absurd hkn (not_lt_of_ge hge)
      · rw [unique_eq_of_existsUnique (hbeta c k) (((heqF k).mp hk hkn.le pr').mpr h1') h1] at h2'
        rw [unique_eq_of_existsUnique (hpair k pr) h2' h2] at h3'
        rw [unique_eq_of_existsUnique (hpair z inn) h3' h3] at h4'
        rw [unique_eq_of_existsUnique (hφg_fun.existsUnique (M := M) ar) h4' h4] at h5'
        exact ⟨fun h ↦ unique_eq_of_existsUnique (hbeta c (k + 1)) h h5 ▸ h5',
          fun h ↦ unique_eq_of_existsUnique (hbeta c' (k + 1)) h h5' ▸ h5⟩
    have h_at_n := (heqF n).mp (pa_induction eqF ![c, c', n] heq_base heq_step n) le_rfl y'
    exact unique_eq_of_existsUnique (hbeta c n) (h_at_n.mpr hy'_beta) hy
  refine ⟨φ, hφ_s1, hφ_fun, iff_eq_of_isProvablyFunctional hφ_fun fun p ↦ ?_⟩
  let F : ℕ → ℕ → ℕ := fun z n ↦ n.rec (f z) fun k ih ↦ g (Nat.pair z (Nat.pair k ih))
  set z := p.unpair.1; set n := p.unpair.2
  let l : List ℕ := List.ofFn fun k : Fin (n + 1) ↦ F z k.val
  have hbeta_l : ∀ k ≤ n, Nat.beta (Nat.unbeta l) k = F z k := fun k hk ↦ by
    have hlen : k < l.length := by simp [l]; omega
    have h := Nat.beta_unbeta_coe l ⟨k, hlen⟩
    change Nat.beta (Nat.unbeta l) k = l[k] at h
    rw [h]; exact List.getElem_ofFn hlen
  simp only [φ, stepBody, realize_bdExLe, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    realize_bdAllLe, BoundedFormula.realize_sup, Term.realize_le, realize_subst3_M,
    realize_subst2_M, realize_pairFormula_iff, realize_betaFormula_iff, hφf, hφg, realize_zero,
    realize_one, realize_add, realize_bvar_M]
  refine ⟨z, Nat.unpair_left_le p, n, Nat.unpair_right_le p, Nat.pair_unpair p, Nat.unbeta l,
    ⟨⟨F z 0, rfl, hbeta_l 0 (Nat.zero_le n)⟩, fun i _ ↦ ?_⟩, hbeta_l n le_rfl⟩
  by_cases hlt : i < n
  · exact Or.inr ⟨F z i, Nat.pair i (F z i), Nat.pair z (Nat.pair i (F z i)), F z (i + 1),
      ⟨⟨⟨⟨hbeta_l i (Nat.le_of_lt hlt), rfl⟩, rfl⟩, rfl⟩, hbeta_l (i + 1) hlt⟩⟩
  · exact Or.inl (Nat.le_of_not_lt hlt)

/-- **$\mathsf{PA}$-Provably Functional $\Sigma_1$-Representability (`Nat.Primrec`)**: every
`Nat.Primrec` function `f : ℕ → ℕ` has an `IsOrderSigma1` graph formula `φ` that is
`IsProvablyFunctional` in `peanoTheory` and represents `f` over `ℕ`. -/
theorem exists_isOrderSigma1_provablyFunctional_of_natPrimrec {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ φ : Language.arithmetic.BoundedFormula Empty 2, φ.IsOrderSigma1 ∧
      IsProvablyFunctional φ ∧ ∀ x y : ℕ, φ.Realize Empty.elim ![x, y] ↔ f x = y := by
  induction hf with
  | zero =>
    exact ⟨(&1 =' 0), (isOrderDelta0_bdEqual_M _ _).isOrderSigma1,
      isProvablyFunctional_of_compatible fun M _ _ _ _ _ ↦
        ⟨0, by simp, fun _ hy ↦ by simpa using hy⟩, fun _ _ ↦ by simp [eq_comm]⟩
  | succ =>
    exact ⟨(&1 =' (&0 + 1)), (isOrderDelta0_bdEqual_M _ _).isOrderSigma1,
      isProvablyFunctional_succ, fun _ _ ↦ by simp [eq_comm]⟩
  | left =>
    have hfun : IsProvablyFunctional (bdExLe (&0) (pairFormula.substBound ![&1, &2, &0])) :=
      isProvablyFunctional_of_compatible fun M _ _ _ _ x ↦ by
        obtain ⟨⟨a, b⟩, ⟨hp, _, hb⟩, hu⟩ := existsUnique_unpair_of_models_peanoTheory x
        refine ⟨a, by
            simp only [realize_bdExLe, realize_subst3_M, realize_bvar_M]; exact ⟨b, hb, hp⟩,
          fun a' ha' ↦ ?_⟩
        simp only [realize_bdExLe, realize_subst3_M, realize_bvar_M] at ha'
        obtain ⟨b', hb', hp'⟩ := ha'
        exact congrArg Prod.fst
          (hu (a', b') ⟨hp', (pairFormula_le_of_models_peanoTheory hp').1, hb'⟩)
    exact ⟨_, (IsOrderDelta0.bdExLe _ (isOrderDelta0_pairFormula.substBound _)).isOrderSigma1, hfun,
      iff_eq_of_isProvablyFunctional hfun fun x ↦ by
        simp only [realize_bdExLe, realize_subst3_M, realize_pairFormula_iff, realize_bvar_M]
        exact ⟨x.unpair.2, Nat.unpair_right_le x, Nat.pair_unpair x⟩⟩
  | right =>
    have hfun : IsProvablyFunctional (bdExLe (&0) (pairFormula.substBound ![&2, &1, &0])) :=
      isProvablyFunctional_of_compatible fun M _ _ _ _ x ↦ by
        obtain ⟨⟨a, b⟩, ⟨hp, ha, _⟩, hu⟩ := existsUnique_unpair_of_models_peanoTheory x
        refine ⟨b, by
            simp only [realize_bdExLe, realize_subst3_M, realize_bvar_M]; exact ⟨a, ha, hp⟩,
          fun b' hb' ↦ ?_⟩
        simp only [realize_bdExLe, realize_subst3_M, realize_bvar_M] at hb'
        obtain ⟨a', ha', hp'⟩ := hb'
        exact congrArg Prod.snd
          (hu (a', b') ⟨hp', ha', (pairFormula_le_of_models_peanoTheory hp').2⟩)
    exact ⟨_, (IsOrderDelta0.bdExLe _ (isOrderDelta0_pairFormula.substBound _)).isOrderSigma1, hfun,
      iff_eq_of_isProvablyFunctional hfun fun x ↦ by
        simp only [realize_bdExLe, realize_subst3_M, realize_pairFormula_iff, realize_bvar_M]
        exact ⟨x.unpair.1, Nat.unpair_left_le x, Nat.pair_unpair x⟩⟩
  | @pair f g _ _ ihf ihg =>
    obtain ⟨φf, hφf_s1, hφf_fun, hφf⟩ := ihf; obtain ⟨φg, hφg_s1, hφg_fun, hφg⟩ := ihg
    have hfun : IsProvablyFunctional (∃' ∃' (φf.substBound ![&0, &2] ⊓ φg.substBound ![&0, &3] ⊓
        pairFormula.substBound ![&2, &3, &1])) :=
      isProvablyFunctional_of_compatible fun M _ _ _ _ x ↦ by
        obtain ⟨u, hu, huu⟩ := hφf_fun.existsUnique (M := M) x
        obtain ⟨v, hv, hvu⟩ := hφg_fun.existsUnique (M := M) x
        obtain ⟨p, hp, hpu⟩ := existsUnique_pairFormula_of_models_peanoTheory u v
        refine ⟨p, by
            simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst2_M,
              realize_subst3_M, realize_bvar_M]; exact ⟨u, v, ⟨hu, hv⟩, hp⟩, fun p' hp' ↦ ?_⟩
        simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst2_M,
          realize_subst3_M, realize_bvar_M] at hp'
        obtain ⟨u', v', ⟨hu', hv'⟩, hp'⟩ := hp'
        rw [huu u' hu', hvu v' hv'] at hp'; exact hpu p' hp'
    exact ⟨_, (((hφf_s1.substBound _).inf (hφg_s1.substBound _)).inf
        (isOrderDelta0_pairFormula.substBound _).isOrderSigma1).ex.ex, hfun,
      iff_eq_of_isProvablyFunctional hfun fun x ↦ by
        simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst2_M,
          realize_subst3_M, hφf, hφg, realize_pairFormula_iff, realize_bvar_M]
        exact ⟨f x, g x, ⟨rfl, rfl⟩, rfl⟩⟩
  | @comp f g _ _ ihf ihg =>
    obtain ⟨φf, hφf_s1, hφf_fun, hφf⟩ := ihf; obtain ⟨φg, hφg_s1, hφg_fun, hφg⟩ := ihg
    have hfun : IsProvablyFunctional (∃' (φg.substBound ![&0, &2] ⊓ φf.substBound ![&2, &1])) :=
      isProvablyFunctional_of_compatible fun M _ _ _ _ x ↦ by
        obtain ⟨z, hz, hzu⟩ := hφg_fun.existsUnique (M := M) x
        obtain ⟨y, hy, hyu⟩ := hφf_fun.existsUnique (M := M) z
        refine ⟨y, by
            simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst2_M,
              realize_bvar_M]; exact ⟨z, hz, hy⟩, fun y' hy' ↦ ?_⟩
        simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst2_M,
          realize_bvar_M] at hy'
        obtain ⟨z', hz', hy'⟩ := hy'; rw [hzu z' hz'] at hy'; exact hyu y' hy'
    exact ⟨_, ((hφg_s1.substBound _).inf (hφf_s1.substBound _)).ex, hfun,
      iff_eq_of_isProvablyFunctional hfun fun x ↦ by
        simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst2_M, hφf,
          hφg, realize_bvar_M]; exact ⟨g x, rfl, rfl⟩⟩
  | prec _ _ ihf ihg =>
    obtain ⟨φf, hφf_s1, hφf_fun, hφf⟩ := ihf; obtain ⟨φg, hφg_s1, hφg_fun, hφg⟩ := ihg
    exact exists_isOrderSigma1_provablyFunctional_prec hφf_s1 hφf_fun hφf hφg_s1 hφg_fun hφg

/-- **$\mathsf{PA}$-Provably Functional $\Sigma_1$-Representability (`Primrec`)**: every primitive
recursive function `f : ℕ → ℕ` has an `IsOrderSigma1` graph formula `φ` that is
`IsProvablyFunctional` in `peanoTheory` and represents `f` over `ℕ`. -/
theorem exists_isOrderSigma1_provablyFunctional_of_primrec {f : ℕ → ℕ} (hf : Primrec f) :
    ∃ φ : Language.arithmetic.BoundedFormula Empty 2, φ.IsOrderSigma1 ∧
      IsProvablyFunctional φ ∧ ∀ x y : ℕ, φ.Realize Empty.elim ![x, y] ↔ f x = y :=
  exists_isOrderSigma1_provablyFunctional_of_natPrimrec (Primrec.nat_iff.mp hf)

end ProvablyFunctional

/-! ### 3. Second-Variable Substitution, Strong Representability, and Diagonalization -/

section SecondNumeralAndDiagonal

/-- Second-variable numeral substitution: given a binary formula `φ : BoundedFormula Empty 2` and
`c : ℕ`, forms $\exists x_1\,(x_1 = \overline{c} \wedge \varphi(x_0, x_1))$. -/
def substSecondNumeral (φ : Language.arithmetic.BoundedFormula Empty 2) (c : ℕ) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  ∃' ((Term.var (Sum.inr (1 : Fin 2))).bdEqual
    (c : Language.arithmetic.Term (Empty ⊕ Fin 2)) ⊓ φ)

/-- Definitional equation unfolding `substSecondNumeral`. -/
theorem substSecondNumeral_def (φ : Language.arithmetic.BoundedFormula Empty 2) (c : ℕ) :
    substSecondNumeral φ c = (∃' ((Term.var (Sum.inr (1 : Fin 2))).bdEqual
      (c : Language.arithmetic.Term (Empty ⊕ Fin 2)) ⊓ φ)) := rfl

/-- Realization of `substSecondNumeral φ c` in any compatible `AddMonoidWithOne` arithmetic
structure `M` agrees with realizing `φ` at `![x, (c : M)]`. -/
@[simp, grind =]
theorem realize_substSecondNumeral_iff {M : Type*} [AddMonoidWithOne M] [Mul M] [LE M]
    [CompatibleArithmetic M] (φ : Language.arithmetic.BoundedFormula Empty 2) (c : ℕ) (x : M) :
    (substSecondNumeral φ c).Realize Empty.elim ![x] ↔ φ.Realize Empty.elim ![x, (c : M)] := by
  simp only [substSecondNumeral, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr, realize_natCast,
    fin_snoc_single, Matrix.cons_val_one, Matrix.cons_val_zero]
  exact ⟨fun ⟨_, ha, hφ⟩ ↦ ha ▸ hφ, fun hφ ↦ ⟨(c : M), rfl, hφ⟩⟩

/-- Second-variable numeral substitution preserves `IsOrderSigma1`. -/
theorem isOrderSigma1_substSecondNumeral {φ : Language.arithmetic.BoundedFormula Empty 2}
    (hφ : φ.IsOrderSigma1) (c : ℕ) : (substSecondNumeral φ c).IsOrderSigma1 :=
  ((BoundedFormula.IsAtomic.equal _ _).isOrderDelta0.isOrderSigma1.inf hφ).ex

/-- The Gödel code of `(n : Language.arithmetic.Term (Empty ⊕ Fin k))` equals `encodeNumeral n`. -/
@[simp, grind =]
theorem encodeTerm_natCast {k : ℕ} (n : ℕ) :
    encodeTerm (n : Language.arithmetic.Term (Empty ⊕ Fin k)) = encodeNumeral n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [ih]

/-- Code-level second-variable numeral substitution: sends the Gödel code `e` of a binary formula
$\varphi(x_0, x_1)$ and `c : ℕ` to the Gödel code of `substSecondNumeral φ c`. -/
def subSecondCode (e c : ℕ) : ℕ :=
  let eqCode := Nat.pair 1 (Nat.pair (Nat.pair 0 1) (encodeNumeral c))
  let notE := Nat.pair 3 (Nat.pair e (Nat.pair 0 0))
  let infCode := Nat.pair 3 (Nat.pair (Nat.pair 3 (Nat.pair eqCode notE)) (Nat.pair 0 0))
  Nat.pair 3 (Nat.pair (Nat.pair 4 (Nat.pair 3 (Nat.pair infCode (Nat.pair 0 0)))) (Nat.pair 0 0))

/-- Definitional equation unfolding `subSecondCode`. -/
theorem subSecondCode_def (e c : ℕ) : subSecondCode e c =
    (let eqCode := Nat.pair 1 (Nat.pair (Nat.pair 0 1) (encodeNumeral c))
     let notE := Nat.pair 3 (Nat.pair e (Nat.pair 0 0))
     let infCode := Nat.pair 3 (Nat.pair (Nat.pair 3 (Nat.pair eqCode notE)) (Nat.pair 0 0))
     Nat.pair 3 (Nat.pair (Nat.pair 4 (Nat.pair 3 (Nat.pair infCode (Nat.pair 0 0))))
       (Nat.pair 0 0))) := rfl

/-- Unary parametric diagonal substitution `diagSub1 e = subSecondCode e e`. -/
def diagSub1 (e : ℕ) : ℕ := subSecondCode e e

/-- Definitional equation unfolding `diagSub1`. -/
theorem diagSub1_def (e : ℕ) : diagSub1 e = subSecondCode e e := rfl

/-- `subSecondCode` is a binary primitive recursive function. -/
theorem primrec₂_subSecondCode : Primrec₂ subSecondCode := by
  have hNot : Primrec fun x : ℕ ↦ Nat.pair 3 (Nat.pair x (Nat.pair 0 0)) :=
    Primrec₂.comp Primrec₂.natPair (Primrec.const 3)
      (Primrec₂.comp Primrec₂.natPair Primrec.id (Primrec.const (Nat.pair 0 0)))
  have hEq : Primrec fun p : ℕ × ℕ ↦ Nat.pair 1 (Nat.pair (Nat.pair 0 1) (encodeNumeral p.2)) :=
    Primrec₂.comp Primrec₂.natPair (Primrec.const 1) (Primrec₂.comp Primrec₂.natPair
      (Primrec.const (Nat.pair 0 1)) (primrec_encodeNumeral.comp Primrec.snd))
  exact hNot.comp (Primrec₂.comp Primrec₂.natPair (Primrec.const 4)
    (hNot.comp (hNot.comp (Primrec₂.comp Primrec₂.natPair (Primrec.const 3)
      (Primrec₂.comp Primrec₂.natPair hEq (hNot.comp Primrec.fst))))))

/-- Parametric diagonal substitution `diagSub1` is primitive recursive. -/
theorem primrec_diagSub1 : Primrec diagSub1 := primrec₂_subSecondCode.comp Primrec.id Primrec.id

/-- Code-level second-variable numeral substitution agrees with
`encodeFormula1 (substSecondNumeral φ c)`. -/
@[simp, grind =]
theorem subSecondCode_encodeBoundedFormula (φ : Language.arithmetic.BoundedFormula Empty 2)
    (c : ℕ) :
    subSecondCode (encodeBoundedFormula φ) c = encodeFormula1 (substSecondNumeral φ c) := by
  rw [encodeFormula1_def, substSecondNumeral_def, subSecondCode_def]
  simp [BoundedFormula.ex, BoundedFormula.not, Min.min]

/-- Code-level parametric diagonal substitution agrees with
`encodeFormula1 (substSecondNumeral φ (encodeBoundedFormula φ))`. -/
@[simp, grind =]
theorem diagSub1_encodeBoundedFormula (φ : Language.arithmetic.BoundedFormula Empty 2) :
    diagSub1 (encodeBoundedFormula φ) =
      encodeFormula1 (substSecondNumeral φ (encodeBoundedFormula φ)) :=
  subSecondCode_encodeBoundedFormula φ (encodeBoundedFormula φ)

private def pairLift (ψ : Language.arithmetic.BoundedFormula Empty 1) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  ∃' (pairFormula.substBound ![&0, &1, &2] ⊓ ψ.substBound ![&2])

private lemma isOrderSigma1_pairLift {ψ : Language.arithmetic.BoundedFormula Empty 1}
    (hψ : ψ.IsOrderSigma1) : (pairLift ψ).IsOrderSigma1 :=
  ((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf (hψ.substBound _)).ex

private lemma realize_pairLift_M {M : Type*} [Language.arithmetic.Structure M]
    (ψ : Language.arithmetic.BoundedFormula Empty 1) (x y : M) :
    (pairLift ψ).Realize Empty.elim ![x, y] ↔
      ∃ p : M, pairFormula.Realize Empty.elim ![x, y, p] ∧ ψ.Realize Empty.elim ![p] := by
  simp only [pairLift, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst3_M,
    realize_subst1_M, realize_bvar_M, fin_snoc_pair, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

private lemma realize_pairLift_nat {ψ : Language.arithmetic.BoundedFormula Empty 1}
    {R : ℕ → ℕ → Prop} (hnat : ∀ p : ℕ, ψ.Realize Empty.elim ![p] ↔ R p.unpair.1 p.unpair.2)
    (m n : ℕ) : (pairLift ψ).Realize Empty.elim ![m, n] ↔ R m n := by
  simp only [realize_pairLift_M, realize_pairFormula_iff, hnat]
  exact ⟨fun ⟨_, hp, hr⟩ ↦ by rw [← hp, Nat.unpair_pair] at hr; exact hr,
    fun hr ↦ ⟨Nat.pair m n, rfl, by simpa using hr⟩⟩

private lemma models_subst1_of_isOrderSigma1 {φ : Language.arithmetic.BoundedFormula Empty 1}
    (hφ : φ.IsOrderSigma1) {n : ℕ} (h : φ.Realize Empty.elim ![n]) :
    peanoTheory ⊨ᵇ substNumeral φ n :=
  Theory.models_sentence_iff.mpr fun _ ↦
    models_of_isOrderSigma1 (isOrderSigma1_substNumeral hφ n)
      ((realize_substNumeral_nat_iff φ n).mpr h)

private lemma models_subst2_of_isOrderSigma1 {φ : Language.arithmetic.BoundedFormula Empty 2}
    (hφ : φ.IsOrderSigma1) {m n : ℕ} (h : φ.Realize Empty.elim ![m, n]) :
    peanoTheory ⊨ᵇ substNumeral (substSecondNumeral φ n) m :=
  Theory.models_sentence_iff.mpr fun _ ↦
    models_of_isOrderSigma1 (isOrderSigma1_substNumeral (isOrderSigma1_substSecondNumeral hφ n) m)
      (by rw [realize_substNumeral_nat_iff, realize_substSecondNumeral_iff]; exact h)

private lemma models_not_subst1_of_disj {φ φNeg : Language.arithmetic.BoundedFormula Empty 1}
    (hdisj : peanoTheory ⊨ᵇ ∀' (φ ⟹ ∼φNeg)) {n : ℕ}
    (hneg : peanoTheory ⊨ᵇ substNumeral φNeg n) : peanoTheory ⊨ᵇ ∼(substNumeral φ n) :=
  peanoTheory_models_of_compatible fun M _ _ _ _ ↦ by
    have hM_neg := (realize_substNumeral_iff φNeg n).mp (hneg.realize_sentence M)
    have hM_disj := (realize_all1_iff (φ ⟹ ∼φNeg)).mp (hdisj.realize_sentence M) (n : M)
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not] at hM_disj
    rw [Sentence.realize_not, realize_substNumeral_iff]; exact fun hφM ↦ hM_disj hφM hM_neg

private lemma models_not_subst2_of_disj {φ φNeg : Language.arithmetic.BoundedFormula Empty 2}
    (hdisj : peanoTheory ⊨ᵇ ∀' ∀' (φ ⟹ ∼φNeg)) {m n : ℕ}
    (hneg : peanoTheory ⊨ᵇ substNumeral (substSecondNumeral φNeg n) m) :
    peanoTheory ⊨ᵇ ∼(substNumeral (substSecondNumeral φ n) m) :=
  peanoTheory_models_of_compatible fun M _ _ _ _ ↦ by
    have hM_neg := hneg.realize_sentence M
    rw [realize_substNumeral_iff, realize_substSecondNumeral_iff] at hM_neg
    have hM_disj := (realize_all2_iff (φ ⟹ ∼φNeg)).mp (hdisj.realize_sentence M) (m : M) (n : M)
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not] at hM_disj
    rw [Sentence.realize_not, realize_substNumeral_iff, realize_substSecondNumeral_iff]
    exact fun hφM ↦ hM_disj hφM hM_neg

/-- **Strong $\Delta_1$-in-$\mathsf{PA}$ Representability of Primitive Recursive Predicates**:
every `PrimrecPred P` (`P : ℕ → Prop`) is represented by `IsOrderSigma1` formulas `φ, φNeg` that
are provably complementary in `peanoTheory` (`peanoTheory ⊨ᵇ ∀' (φ ⇔ ∼φNeg)`), with strong numeral
provability and refutability in `peanoTheory`. -/
theorem exists_isOrderSigma1_strong_of_primrecPred {P : ℕ → Prop} (hP : PrimrecPred P) :
    ∃ φ φNeg : Language.arithmetic.BoundedFormula Empty 1,
      φ.IsOrderSigma1 ∧ φNeg.IsOrderSigma1 ∧ (peanoTheory ⊨ᵇ ∀' (φ ⇔ ∼φNeg)) ∧
      (∀ n : ℕ, P n → peanoTheory ⊨ᵇ substNumeral φ n) ∧
      (∀ n : ℕ, ¬ P n → peanoTheory ⊨ᵇ ∼(substNumeral φ n)) ∧
      (∀ n : ℕ, φ.Realize Empty.elim ![n] ↔ P n) := by
  classical
  let f : ℕ → ℕ := fun n ↦ cond (decide (P n)) 1 0
  obtain ⟨φf, hφf_s1, hφf_fun, hφf_nat⟩ := exists_isOrderSigma1_provablyFunctional_of_primrec
    (Primrec.cond hP.decide (Primrec.const 1) (Primrec.const 0) : Primrec f)
  let φ : Language.arithmetic.BoundedFormula Empty 1 := φf.substBound ![&0, 1]
  let φNeg : Language.arithmetic.BoundedFormula Empty 1 :=
    ∃' (φf.substBound ![&0, &1] ⊓ ∼(&1 =' 1))
  have hφ_s1 : φ.IsOrderSigma1 := hφf_s1.substBound _
  have hφNeg_s1 : φNeg.IsOrderSigma1 :=
    ((hφf_s1.substBound _).inf (isOrderDelta0_bdEqual_M _ _).not.isOrderSigma1).ex
  have hiff : peanoTheory ⊨ᵇ ∀' (φ ⇔ ∼φNeg) := peanoTheory_models_of_compatible fun M _ _ _ _ ↦ by
    rw [realize_all1_iff]; intro x
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_not, φ, φNeg,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
      realize_subst2_M, realize_one, realize_bvar_M, fin_snoc_single, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    obtain ⟨y, hy, hy_uniq⟩ := hφf_fun.existsUnique (M := M) x
    exact ⟨fun h1 ⟨z, hz, hz1⟩ ↦ hz1 ((hy_uniq z hz).trans (hy_uniq 1 h1).symm),
      fun hno ↦ if hy1 : y = 1 then hy1 ▸ hy else absurd ⟨y, hy, hy1⟩ hno⟩
  have hnat : ∀ n : ℕ, φ.Realize Empty.elim ![n] ↔ P n := fun n ↦ by
    simp only [φ, realize_subst2_M, hφf_nat, realize_one, realize_bvar_M, Matrix.cons_val_zero]
    by_cases h : P n <;> simp [h]
  refine ⟨φ, φNeg, hφ_s1, hφNeg_s1, hiff,
    fun n hn ↦ models_subst1_of_isOrderSigma1 hφ_s1 ((hnat n).mpr hn),
    fun n hn ↦ models_not_subst1_of_disj (peanoTheory_models_of_compatible fun M _ _ _ _ ↦ by
      rw [realize_all1_iff]; intro x
      have h := (realize_all1_iff (φ ⇔ ∼φNeg)).mp (hiff.realize_sentence M) x
      simp only [BoundedFormula.realize_iff, BoundedFormula.realize_imp] at h ⊢; exact h.mp)
      (models_subst1_of_isOrderSigma1 hφNeg_s1 ?_), hnat⟩
  simp only [φNeg, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_subst2_M, hφf_nat,
    realize_one, realize_bvar_M, fin_snoc_single, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨0, by simp [hn], zero_ne_one⟩

/-- Binary strong $\Delta_1$-in-$\mathsf{PA}$ representability for `PrimrecRel R`. -/
theorem exists_isOrderSigma1_strong_of_primrecRel {R : ℕ → ℕ → Prop} (hR : PrimrecRel R) :
    ∃ φ φNeg : Language.arithmetic.BoundedFormula Empty 2,
      φ.IsOrderSigma1 ∧ φNeg.IsOrderSigma1 ∧ (peanoTheory ⊨ᵇ ∀' ∀' (φ ⇔ ∼φNeg)) ∧
      (∀ m n : ℕ, R m n → peanoTheory ⊨ᵇ substNumeral (substSecondNumeral φ n) m) ∧
      (∀ m n : ℕ, ¬ R m n → peanoTheory ⊨ᵇ ∼(substNumeral (substSecondNumeral φ n) m)) ∧
      (∀ m n : ℕ, φ.Realize Empty.elim ![m, n] ↔ R m n) := by
  obtain ⟨ψ, ψNeg, hψ_s1, hψNeg_s1, hiff, _, _, hnat⟩ := exists_isOrderSigma1_strong_of_primrecPred
    (hR.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
  have hiff2 : peanoTheory ⊨ᵇ ∀' ∀' (pairLift ψ ⇔ ∼(pairLift ψNeg)) :=
    peanoTheory_models_of_compatible fun M _ _ _ _ ↦ by
      rw [realize_all2_iff]; intro x y
      have hψiff := (realize_all1_iff (ψ ⇔ ∼ψNeg)).mp (hiff.realize_sentence M)
      simp only [BoundedFormula.realize_iff, BoundedFormula.realize_not, realize_pairLift_M]
        at hψiff ⊢
      obtain ⟨p, hp, hp_uniq⟩ := existsUnique_pairFormula_of_models_peanoTheory x y
      exact ⟨fun ⟨p1, hp1, h1⟩ ⟨p2, hp2, h2⟩ ↦
          (hψiff p).mp (hp_uniq p1 hp1 ▸ h1) (hp_uniq p2 hp2 ▸ h2),
        fun hno ↦ ⟨p, hp, (hψiff p).mpr fun hneg ↦ hno ⟨p, hp, hneg⟩⟩⟩
  have hnat2 := realize_pairLift_nat hnat
  refine ⟨pairLift ψ, pairLift ψNeg, isOrderSigma1_pairLift hψ_s1, isOrderSigma1_pairLift hψNeg_s1,
    hiff2, fun m n hmn ↦ models_subst2_of_isOrderSigma1 (isOrderSigma1_pairLift hψ_s1)
      ((hnat2 m n).mpr hmn),
    fun m n hmn ↦ models_not_subst2_of_disj (peanoTheory_models_of_compatible fun M _ _ _ _ ↦ by
      rw [realize_all2_iff]; intro x y
      have h := (realize_all2_iff (pairLift ψ ⇔ ∼(pairLift ψNeg))).mp (hiff2.realize_sentence M) x y
      simp only [BoundedFormula.realize_iff, BoundedFormula.realize_imp] at h ⊢; exact h.mp)
      (models_subst2_of_isOrderSigma1 (isOrderSigma1_pairLift hψNeg_s1) ?_), hnat2⟩
  have hψiffN := (realize_all1_iff (ψ ⇔ ∼ψNeg)).mp (hiff.realize_sentence ℕ) (Nat.pair m n)
  simp only [BoundedFormula.realize_iff, BoundedFormula.realize_not] at hψiffN
  simp only [realize_pairLift_M, realize_pairFormula_iff]
  exact ⟨Nat.pair m n, rfl, by_contra fun hno ↦
    hmn (by simpa only [Nat.unpair_pair] using (hnat (Nat.pair m n)).mp (hψiffN.mpr hno))⟩

/-- **Strong $\Sigma_1$-Representability of Computable Predicates (Rosser witness comparison)**:
every computable predicate `P : ℕ → Prop` (`ComputablePred P`) admits `IsOrderSigma1` formulas
`φ, φNeg` that are provably disjoint in `peanoTheory` (`peanoTheory ⊨ᵇ ∀' (φ ⟹ ∼φNeg)`), strongly
represent `P` and `¬ P` via numerals in `peanoTheory`, and define `P` and `¬ P` over `ℕ`. -/
theorem exists_isOrderSigma1_strong_of_computablePred {P : ℕ → Prop} (hP : ComputablePred P) :
    ∃ φ φNeg : Language.arithmetic.BoundedFormula Empty 1,
      φ.IsOrderSigma1 ∧ φNeg.IsOrderSigma1 ∧ (peanoTheory ⊨ᵇ ∀' (φ ⟹ ∼φNeg)) ∧
      (∀ n : ℕ, P n → peanoTheory ⊨ᵇ substNumeral φ n) ∧
      (∀ n : ℕ, ¬ P n → peanoTheory ⊨ᵇ substNumeral φNeg n) ∧
      (∀ n : ℕ, ¬ P n → peanoTheory ⊨ᵇ ∼(substNumeral φ n)) ∧
      (∀ n : ℕ, φ.Realize Empty.elim ![n] ↔ P n) ∧
      (∀ n : ℕ, φNeg.Realize Empty.elim ![n] ↔ ¬ P n) := by
  obtain ⟨r₁, hr₁, hP₁⟩ := rePred_iff_exists_primrec₂_bool.mp hP.to_re
  obtain ⟨r₂, hr₂, hP₂⟩ := rePred_iff_exists_primrec₂_bool.mp hP.not.to_re
  obtain ⟨ψ₁, ψ₁Neg, hψ₁_s1, hψ₁Neg_s1, hiff₁, _, _, hnat₁⟩ :=
    exists_isOrderSigma1_strong_of_primrecRel
      ((Primrec.eq.comp hr₁ (Primrec.const true)).primrecRel)
  obtain ⟨ψ₂, ψ₂Neg, hψ₂_s1, hψ₂Neg_s1, hiff₂, _, _, hnat₂⟩ :=
    exists_isOrderSigma1_strong_of_primrecRel
      ((Primrec.eq.comp hr₂ (Primrec.const true)).primrecRel)
  let φ : Language.arithmetic.BoundedFormula Empty 1 :=
    ∃' (ψ₁.substBound ![&0, &1] ⊓ bdAllLe (&1) (ψ₂Neg.substBound ![&0, &2]))
  let φNeg : Language.arithmetic.BoundedFormula Empty 1 := ∃' (ψ₂.substBound ![&0, &1] ⊓
    bdAllLe (&1) (Term.le (L := Language.arithmetic) (&1) (&2) ⊔ ψ₁Neg.substBound ![&0, &2]))
  have hφ_s1 : φ.IsOrderSigma1 :=
    ((hψ₁_s1.substBound _).inf (.bdAllLe _ (hψ₂Neg_s1.substBound _))).ex
  have hφNeg_s1 : φNeg.IsOrderSigma1 := ((hψ₂_s1.substBound _).inf
    (.bdAllLe _ ((isOrderDelta0_term_le_M _ _).isOrderSigma1.sup (hψ₁Neg_s1.substBound _)))).ex
  have hdisj : peanoTheory ⊨ᵇ ∀' (φ ⟹ ∼φNeg) := peanoTheory_models_of_compatible fun M _ _ _ _ ↦ by
    rw [realize_all1_iff]; intro x
    have hi1 := (realize_all2_iff (ψ₁ ⇔ ∼ψ₁Neg)).mp (hiff₁.realize_sentence M)
    have hi2 := (realize_all2_iff (ψ₂ ⇔ ∼ψ₂Neg)).mp (hiff₂.realize_sentence M)
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_not] at hi1 hi2
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not, φ, φNeg,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_bdAllLe,
      BoundedFormula.realize_sup, Term.realize_le, realize_subst2_M, realize_bvar_M,
      fin_snoc_single, fin_snoc_pair, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rintro ⟨w₁, hw₁, hall₂⟩ ⟨w₂, hw₂, hall₁⟩
    rcases le_or_gt w₂ w₁ with hle | hlt
    · exact (hi2 x w₂).mp hw₂ (hall₂ w₂ hle)
    · exact (hall₁ w₁ hlt.le).elim (not_lt_of_ge · hlt) ((hi1 x w₁).mp hw₁)
  have hnat_φ : ∀ n : ℕ, φ.Realize Empty.elim ![n] ↔ P n := fun n ↦ by
    have hi2 := (realize_all2_iff (ψ₂ ⇔ ∼ψ₂Neg)).mp (hiff₂.realize_sentence ℕ)
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_not] at hi2
    simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_bdAllLe,
      realize_subst2_M, hnat₁, realize_bvar_M, fin_snoc_single, fin_snoc_pair,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    exact ⟨fun ⟨w, hw, _⟩ ↦ (hP₁ n).mpr ⟨w, hw⟩, fun hPn ↦ by
      obtain ⟨w, hw⟩ := (hP₁ n).mp hPn
      exact ⟨w, hw, fun v _ ↦ by_contra fun hno ↦
        ((hP₂ n).mpr ⟨v, (hnat₂ n v).mp ((hi2 n v).mpr hno)⟩) hPn⟩⟩
  have hnat_φNeg : ∀ n : ℕ, φNeg.Realize Empty.elim ![n] ↔ ¬ P n := fun n ↦ by
    have hi1 := (realize_all2_iff (ψ₁ ⇔ ∼ψ₁Neg)).mp (hiff₁.realize_sentence ℕ)
    simp only [BoundedFormula.realize_iff, BoundedFormula.realize_not] at hi1
    simp only [φNeg, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_bdAllLe,
      BoundedFormula.realize_sup, Term.realize_le, realize_subst2_M, hnat₂, realize_bvar_M,
      fin_snoc_single, fin_snoc_pair, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    exact ⟨fun ⟨w, hw, _⟩ ↦ (hP₂ n).mpr ⟨w, hw⟩, fun hnPn ↦ by
      obtain ⟨w, hw⟩ := (hP₂ n).mp hnPn
      exact ⟨w, hw, fun v _ ↦ Or.inr <| by_contra fun hno ↦
        hnPn ((hP₁ n).mpr ⟨v, (hnat₁ n v).mp ((hi1 n v).mpr hno)⟩)⟩⟩
  exact ⟨φ, φNeg, hφ_s1, hφNeg_s1, hdisj,
    fun n hn ↦ models_subst1_of_isOrderSigma1 hφ_s1 ((hnat_φ n).mpr hn),
    fun n hn ↦ models_subst1_of_isOrderSigma1 hφNeg_s1 ((hnat_φNeg n).mpr hn),
    fun n hn ↦ models_not_subst1_of_disj hdisj
      (models_subst1_of_isOrderSigma1 hφNeg_s1 ((hnat_φNeg n).mpr hn)), hnat_φ, hnat_φNeg⟩

/-- Binary strong $\Sigma_1$-representability for computable binary predicates
`ComputablePred fun p : ℕ × ℕ ↦ R p.1 p.2`. -/
theorem exists_isOrderSigma1_strong_of_computablePred₂ {R : ℕ → ℕ → Prop}
    (hR : ComputablePred fun p : ℕ × ℕ ↦ R p.1 p.2) :
    ∃ φ φNeg : Language.arithmetic.BoundedFormula Empty 2,
      φ.IsOrderSigma1 ∧ φNeg.IsOrderSigma1 ∧ (peanoTheory ⊨ᵇ ∀' ∀' (φ ⟹ ∼φNeg)) ∧
      (∀ m n : ℕ, R m n → peanoTheory ⊨ᵇ substNumeral (substSecondNumeral φ n) m) ∧
      (∀ m n : ℕ, ¬ R m n → peanoTheory ⊨ᵇ substNumeral (substSecondNumeral φNeg n) m) ∧
      (∀ m n : ℕ, ¬ R m n → peanoTheory ⊨ᵇ ∼(substNumeral (substSecondNumeral φ n) m)) ∧
      (∀ m n : ℕ, φ.Realize Empty.elim ![m, n] ↔ R m n) ∧
      (∀ m n : ℕ, φNeg.Realize Empty.elim ![m, n] ↔ ¬ R m n) := by
  classical
  obtain ⟨ψ, ψNeg, hψ_s1, hψNeg_s1, hdisj, _, _, _, hnat, hnatNeg⟩ :=
    exists_isOrderSigma1_strong_of_computablePred
      (Computable.computablePred (hR.decide.comp Primrec.unpair.to_comp))
  have hdisj2 : peanoTheory ⊨ᵇ ∀' ∀' (pairLift ψ ⟹ ∼(pairLift ψNeg)) :=
    peanoTheory_models_of_compatible fun M _ _ _ _ ↦ by
      rw [realize_all2_iff]; intro x y
      have hψd := (realize_all1_iff (ψ ⟹ ∼ψNeg)).mp (hdisj.realize_sentence M)
      simp only [BoundedFormula.realize_imp, BoundedFormula.realize_not, realize_pairLift_M]
        at hψd ⊢
      rintro ⟨p1, hp1, h1⟩ ⟨p2, hp2, h2⟩
      obtain ⟨p, _, hp_uniq⟩ := existsUnique_pairFormula_of_models_peanoTheory x y
      exact hψd p (hp_uniq p1 hp1 ▸ h1) (hp_uniq p2 hp2 ▸ h2)
  have hnat2 := realize_pairLift_nat hnat
  have hnatNeg2 := realize_pairLift_nat (R := fun a b ↦ ¬ R a b) hnatNeg
  exact ⟨pairLift ψ, pairLift ψNeg, isOrderSigma1_pairLift hψ_s1, isOrderSigma1_pairLift hψNeg_s1,
    hdisj2,
    fun m n hmn ↦ models_subst2_of_isOrderSigma1 (isOrderSigma1_pairLift hψ_s1)
      ((hnat2 m n).mpr hmn),
    fun m n hmn ↦ models_subst2_of_isOrderSigma1 (isOrderSigma1_pairLift hψNeg_s1)
      ((hnatNeg2 m n).mpr hmn),
    fun m n hmn ↦ models_not_subst2_of_disj hdisj2
      (models_subst2_of_isOrderSigma1 (isOrderSigma1_pairLift hψNeg_s1) ((hnatNeg2 m n).mpr hmn)),
    hnat2, hnatNeg2⟩

private lemma exists_pa_diagonal_fixedPoint_full (ψ : Language.arithmetic.BoundedFormula Empty 1) :
    ∃ σ : Language.arithmetic.Sentence, (ψ.IsOrderSigma1 → σ.IsOrderSigma1) ∧
      peanoTheory ⊨ᵇ (σ ⇔ substNumeral ψ (encodeSentence σ)) := by
  obtain ⟨φD, hφD_s1, hφD_fun, hφD_nat⟩ :=
    exists_isOrderSigma1_provablyFunctional_of_primrec primrec_diagSub
  let θ : Language.arithmetic.BoundedFormula Empty 1 :=
    ∃' (φD.substBound ![&0, &1] ⊓ ψ.substBound ![&1])
  refine ⟨substNumeral θ (encodeFormula1 θ),
    fun hψ ↦ isOrderSigma1_substNumeral ((hφD_s1.substBound _).inf (hψ.substBound _)).ex _,
    peanoTheory_models_of_compatible fun M _ _ _ _ ↦ ?_⟩
  rw [Sentence.realize_iff, realize_substNumeral_iff, realize_substNumeral_iff,
    ← diagSub_encodeFormula1 θ]; generalize encodeFormula1 θ = c
  simp only [θ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst2_M,
    realize_subst1_M, realize_bvar_M, fin_snoc_single, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨fun ⟨y, hy, hψy⟩ ↦
      (realize_provablyFunctional_natCast_iff hφD_s1 hφD_fun hφD_nat c y).mp hy ▸ hψy,
    fun hψd ↦ ⟨(diagSub c : M),
      (realize_provablyFunctional_natCast_iff hφD_s1 hφD_fun hφD_nat c _).mpr rfl, hψd⟩⟩

/-- **$\mathsf{PA}$-Provable Gödel–Carnap Diagonal Lemma ($\Sigma_1$-preserving 0-ary form)**. -/
theorem exists_pa_diagonal_fixedPoint_isOrderSigma1
    {ψ : Language.arithmetic.BoundedFormula Empty 1} (hψ : ψ.IsOrderSigma1) :
    ∃ σ : Language.arithmetic.Sentence, σ.IsOrderSigma1 ∧
      peanoTheory ⊨ᵇ (σ ⇔ substNumeral ψ (encodeSentence σ)) :=
  let ⟨σ, h1, h2⟩ := exists_pa_diagonal_fixedPoint_full ψ; ⟨σ, h1 hψ, h2⟩
/-- **$\mathsf{PA}$-Provable Gödel–Carnap Diagonal Lemma (0-ary form)**. -/
theorem exists_pa_diagonal_fixedPoint (ψ : Language.arithmetic.BoundedFormula Empty 1) :
    ∃ σ : Language.arithmetic.Sentence,
      peanoTheory ⊨ᵇ (σ ⇔ substNumeral ψ (encodeSentence σ)) :=
  let ⟨σ, _, h2⟩ := exists_pa_diagonal_fixedPoint_full ψ; ⟨σ, h2⟩

private lemma exists_pa_diagonal_fixedPoint₁_full (ψ : Language.arithmetic.BoundedFormula Empty 2) :
    ∃ α : Language.arithmetic.BoundedFormula Empty 1, (ψ.IsOrderSigma1 → α.IsOrderSigma1) ∧
      peanoTheory ⊨ᵇ ∀' (α ⇔ substSecondNumeral ψ (encodeFormula1 α)) := by
  obtain ⟨φD, hφD_s1, hφD_fun, hφD_nat⟩ :=
    exists_isOrderSigma1_provablyFunctional_of_primrec primrec_diagSub1
  let θ : Language.arithmetic.BoundedFormula Empty 2 :=
    ∃' (φD.substBound ![&1, &2] ⊓ ψ.substBound ![&0, &2])
  refine ⟨substSecondNumeral θ (encodeBoundedFormula θ),
    fun hψ ↦ isOrderSigma1_substSecondNumeral ((hφD_s1.substBound _).inf (hψ.substBound _)).ex _,
    peanoTheory_models_of_compatible fun M _ _ _ _ ↦ ?_⟩
  rw [realize_all1_iff]; intro x
  simp only [BoundedFormula.realize_iff, realize_substSecondNumeral_iff,
    ← diagSub1_encodeBoundedFormula θ]; generalize encodeBoundedFormula θ = c
  simp only [θ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst2_M,
    realize_bvar_M, fin_snoc_pair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  exact ⟨fun ⟨y, hy, hψy⟩ ↦
      (realize_provablyFunctional_natCast_iff hφD_s1 hφD_fun hφD_nat c y).mp hy ▸ hψy,
    fun hψd ↦ ⟨(diagSub1 c : M),
      (realize_provablyFunctional_natCast_iff hφD_s1 hφD_fun hφD_nat c _).mpr rfl, hψd⟩⟩

/-- **$\mathsf{PA}$-Provable Parametric 1-ary Gödel–Carnap Diagonal Lemma ($\Sigma_1$-preserving)**.
-/
theorem exists_pa_diagonal_fixedPoint₁_isOrderSigma1
    {ψ : Language.arithmetic.BoundedFormula Empty 2} (hψ : ψ.IsOrderSigma1) :
    ∃ α : Language.arithmetic.BoundedFormula Empty 1, α.IsOrderSigma1 ∧
      peanoTheory ⊨ᵇ ∀' (α ⇔ substSecondNumeral ψ (encodeFormula1 α)) :=
  let ⟨α, h1, h2⟩ := exists_pa_diagonal_fixedPoint₁_full ψ; ⟨α, h1 hψ, h2⟩
/-- **$\mathsf{PA}$-Provable Parametric 1-ary Gödel–Carnap Diagonal Lemma**. -/
theorem exists_pa_diagonal_fixedPoint₁ (ψ : Language.arithmetic.BoundedFormula Empty 2) :
    ∃ α : Language.arithmetic.BoundedFormula Empty 1,
      peanoTheory ⊨ᵇ ∀' (α ⇔ substSecondNumeral ψ (encodeFormula1 α)) :=
  let ⟨α, _, h2⟩ := exists_pa_diagonal_fixedPoint₁_full ψ; ⟨α, h2⟩

end SecondNumeralAndDiagonal

/-! ### 4. Explicit Provably Functional Formulas for Syntactic Code Operations -/

section SyntacticCodeFormulas

/-- Ordered $\Delta_0$-formula (`&0 = x`, `&1 = y`) defining the graph of syntactic negation on
Gödel codes, `y = Nat.pair 3 (Nat.pair x (Nat.pair 0 0))`. -/
def negCodeFormula : Language.arithmetic.BoundedFormula Empty 2 :=
  bdExLe (&1) (pairFormula.substBound ![&0, 0, &2] ⊓ pairFormula.substBound ![1 + 1 + 1, &2, &1])
/-- Definitional equation unfolding `negCodeFormula`. -/
theorem negCodeFormula_def : negCodeFormula = bdExLe (&1)
    (pairFormula.substBound ![&0, 0, &2] ⊓ pairFormula.substBound ![1 + 1 + 1, &2, &1]) := rfl
/-- `negCodeFormula` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_negCodeFormula : negCodeFormula.IsOrderDelta0 :=
  .bdExLe _ ((isOrderDelta0_pairFormula.substBound _).inf (isOrderDelta0_pairFormula.substBound _))
private lemma realize_negCodeFormula_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (x y : M) :
    negCodeFormula.Realize Empty.elim ![x, y] ↔
      ∃ u ≤ y, pairFormula.Realize Empty.elim ![x, 0, u] ∧
        pairFormula.Realize Empty.elim ![1 + 1 + 1, u, y] := by
  rw [negCodeFormula_def]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M, realize_zero,
    realize_add, realize_one, realize_bvar_M, fin_snoc_pair, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
/-- `negCodeFormula` is provably functional in `peanoTheory`. -/
theorem isProvablyFunctional_negCodeFormula : IsProvablyFunctional negCodeFormula :=
  isProvablyFunctional_of_compatible fun M _ _ _ _ x ↦ by
    obtain ⟨u, hu, hu_uniq⟩ := existsUnique_pairFormula_of_models_peanoTheory x (0 : M)
    obtain ⟨y, hy, hy_uniq⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) u
    exact ⟨y, (realize_negCodeFormula_M x y).mpr ⟨u, (pairFormula_le_of_models_peanoTheory hy).2,
        hu, hy⟩, fun y' hy' ↦ by
      obtain ⟨u', _, hu', hy''⟩ := (realize_negCodeFormula_M x y').mp hy'
      rw [hu_uniq u' hu'] at hy''; exact hy_uniq y' hy''⟩
/-- Over `ℕ`, `negCodeFormula` defines the exact syntactic negation graph on Gödel codes. -/
@[simp, grind =]
theorem realize_negCodeFormula_iff (x y : ℕ) :
    negCodeFormula.Realize Empty.elim ![x, y] ↔ Nat.pair 3 (Nat.pair x (Nat.pair 0 0)) = y :=
  iff_eq_of_isProvablyFunctional isProvablyFunctional_negCodeFormula (fun x ↦
    (realize_negCodeFormula_M x _).mpr ⟨Nat.pair x 0, Nat.right_le_pair 3 _, by simp, by simp⟩) x y

/-- Ordered $\Delta_0$-formula (`&0 = x`, `&1 = y`, `&2 = z`) defining the graph of syntactic
implication on Gödel codes, `z = Nat.pair 3 (Nat.pair x y)`. -/
def impCodeFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  bdExLe (&2) (pairFormula.substBound ![&0, &1, &3] ⊓ pairFormula.substBound ![1 + 1 + 1, &3, &2])
/-- Definitional equation unfolding `impCodeFormula`. -/
theorem impCodeFormula_def : impCodeFormula = bdExLe (&2)
    (pairFormula.substBound ![&0, &1, &3] ⊓ pairFormula.substBound ![1 + 1 + 1, &3, &2]) := rfl
/-- `impCodeFormula` is an ordered $\Delta_0$-formula. -/
theorem isOrderDelta0_impCodeFormula : impCodeFormula.IsOrderDelta0 :=
  .bdExLe _ ((isOrderDelta0_pairFormula.substBound _).inf (isOrderDelta0_pairFormula.substBound _))
private lemma realize_impCodeFormula_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (x y z : M) :
    impCodeFormula.Realize Empty.elim ![x, y, z] ↔
      ∃ u ≤ z, pairFormula.Realize Empty.elim ![x, y, u] ∧
        pairFormula.Realize Empty.elim ![1 + 1 + 1, u, z] := by
  rw [impCodeFormula_def]
  simp only [realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M, realize_add,
    realize_one, realize_bvar_M, fin_snoc_triple, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
/-- `impCodeFormula` is provably total and functional in every compatible `M ⊨ peanoTheory`. -/
theorem existsUnique_impCodeFormula_of_models_peanoTheory {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory] (x y : M) :
    ∃! z : M, impCodeFormula.Realize Empty.elim ![x, y, z] := by
  obtain ⟨u, hu, hu_uniq⟩ := existsUnique_pairFormula_of_models_peanoTheory x y
  obtain ⟨z, hz, hz_uniq⟩ := existsUnique_pairFormula_of_models_peanoTheory ((1 : M) + 1 + 1) u
  exact ⟨z, (realize_impCodeFormula_M x y z).mpr ⟨u, (pairFormula_le_of_models_peanoTheory hz).2,
      hu, hz⟩, fun z' hz' ↦ by
    obtain ⟨u', _, hu', hz''⟩ := (realize_impCodeFormula_M x y z').mp hz'
    rw [hu_uniq u' hu'] at hz''; exact hz_uniq z' hz''⟩
/-- Over `ℕ`, `impCodeFormula` defines the exact syntactic implication graph on Gödel codes. -/
@[simp, grind =]
theorem realize_impCodeFormula_iff (x y z : ℕ) :
    impCodeFormula.Realize Empty.elim ![x, y, z] ↔ Nat.pair 3 (Nat.pair x y) = z := by
  have hval : impCodeFormula.Realize Empty.elim ![x, y, Nat.pair 3 (Nat.pair x y)] :=
    (realize_impCodeFormula_M x y _).mpr ⟨Nat.pair x y, Nat.right_le_pair 3 _, by simp, by simp⟩
  exact ⟨fun hz ↦ unique_eq_of_existsUnique
      (existsUnique_impCodeFormula_of_models_peanoTheory (M := ℕ) x y) hval hz,
    fun heq ↦ heq ▸ hval⟩

/-- An `IsOrderSigma1`, `peanoTheory`-provably functional formula representing `encodeNumeral`. -/
noncomputable def encodeNumeralFormula : Language.arithmetic.BoundedFormula Empty 2 :=
  (exists_isOrderSigma1_provablyFunctional_of_primrec primrec_encodeNumeral).choose
/-- `encodeNumeralFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_encodeNumeralFormula : encodeNumeralFormula.IsOrderSigma1 :=
  (exists_isOrderSigma1_provablyFunctional_of_primrec primrec_encodeNumeral).choose_spec.1
/-- `encodeNumeralFormula` is provably functional in `peanoTheory`. -/
theorem isProvablyFunctional_encodeNumeralFormula : IsProvablyFunctional encodeNumeralFormula :=
  (exists_isOrderSigma1_provablyFunctional_of_primrec primrec_encodeNumeral).choose_spec.2.1
/-- Over `ℕ`, `encodeNumeralFormula` defines the exact graph `encodeNumeral n = y`. -/
@[simp, grind =]
theorem realize_encodeNumeralFormula_iff (n y : ℕ) :
    encodeNumeralFormula.Realize Empty.elim ![n, y] ↔ encodeNumeral n = y :=
  (exists_isOrderSigma1_provablyFunctional_of_primrec primrec_encodeNumeral).choose_spec.2.2 n y
/-- Over any compatible `M ⊨ peanoTheory`, `encodeNumeralFormula` evaluates `(n : M)` to
`(encodeNumeral n : M)`. -/
theorem realize_encodeNumeralFormula_natCast_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (n : ℕ) (y : M) :
    encodeNumeralFormula.Realize Empty.elim ![(n : M), y] ↔ y = (encodeNumeral n : M) :=
  realize_provablyFunctional_natCast_iff isOrderSigma1_encodeNumeralFormula
    isProvablyFunctional_encodeNumeralFormula realize_encodeNumeralFormula_iff n y

/-- An `IsOrderSigma1` formula (`&0 = c`, `&1 = n`, `&2 = y`) defining the graph of
`subCode c n = y`, provably total and functional in every compatible model `M ⊨ peanoTheory`. -/
noncomputable def subCodeFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  ∃' (pairFormula.substBound ![&0, &1, &3] ⊓
    (exists_isOrderSigma1_provablyFunctional_of_primrec
      (primrec₂_subCode.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp Primrec.unpair))).choose.substBound ![&3, &2])
/-- `subCodeFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_subCodeFormula : subCodeFormula.IsOrderSigma1 :=
  ((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
    ((exists_isOrderSigma1_provablyFunctional_of_primrec
      (primrec₂_subCode.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp Primrec.unpair))).choose_spec.1.substBound _)).ex
private lemma realize_subCodeFormula_M {M : Type*} [Language.arithmetic.Structure M] (c n y : M) :
    subCodeFormula.Realize Empty.elim ![c, n, y] ↔
      ∃ p : M, pairFormula.Realize Empty.elim ![c, n, p] ∧
        (exists_isOrderSigma1_provablyFunctional_of_primrec
          (primrec₂_subCode.comp (Primrec.fst.comp Primrec.unpair)
            (Primrec.snd.comp Primrec.unpair))).choose.Realize Empty.elim ![p, y] := by
  simp only [subCodeFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_subst3_M, realize_subst2_M, realize_bvar_M, fin_snoc_triple, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
/-- `subCodeFormula` is provably total and functional in every compatible `M ⊨ peanoTheory`. -/
theorem existsUnique_subCodeFormula_of_models_peanoTheory {M : Type*} [CommSemiring M]
    [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory] (c n : M) :
    ∃! y : M, subCodeFormula.Realize Empty.elim ![c, n, y] := by
  have hfun := (exists_isOrderSigma1_provablyFunctional_of_primrec
    (primrec₂_subCode.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair))).choose_spec.2.1
  obtain ⟨p, hp, hp_uniq⟩ := existsUnique_pairFormula_of_models_peanoTheory c n
  obtain ⟨y, hy, hy_uniq⟩ := hfun.existsUnique (M := M) p
  exact ⟨y, (realize_subCodeFormula_M c n y).mpr ⟨p, hp, hy⟩, fun y' hy' ↦ by
    obtain ⟨p', hp', hy''⟩ := (realize_subCodeFormula_M c n y').mp hy'
    rw [hp_uniq p' hp'] at hy''; exact hy_uniq y' hy''⟩
/-- Over `ℕ`, `subCodeFormula` defines the exact graph `subCode c n = y`. -/
@[simp, grind =]
theorem realize_subCodeFormula_iff (c n y : ℕ) :
    subCodeFormula.Realize Empty.elim ![c, n, y] ↔ subCode c n = y := by
  have hnat := (exists_isOrderSigma1_provablyFunctional_of_primrec
    (primrec₂_subCode.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair))).choose_spec.2.2
  simp only [realize_subCodeFormula_M, realize_pairFormula_iff, hnat]
  exact ⟨fun ⟨_, hp, hy⟩ ↦ by rw [← hp, Nat.unpair_pair] at hy; exact hy,
    fun hy ↦ ⟨Nat.pair c n, rfl, by simpa only [Nat.unpair_pair] using hy⟩⟩
/-- Over any compatible `M ⊨ peanoTheory`, `subCodeFormula` evaluates `(c : M), (n : M)` to
`(subCode c n : M)`. -/
theorem realize_subCodeFormula_natCast_iff {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] (c n : ℕ) (y : M) :
    subCodeFormula.Realize Empty.elim ![(c : M), (n : M), y] ↔ y = (subCode c n : M) := by
  have hM : subCodeFormula.Realize Empty.elim ![(c : M), (n : M), (subCode c n : M)] := by
    have h := realize_isOrderSigma1_of_nat (M := M) isOrderSigma1_subCodeFormula
      ((realize_subCodeFormula_iff c n (subCode c n)).mpr rfl)
    have he1 : standardEmbedding M ∘ Empty.elim = Empty.elim := funext fun e ↦ e.elim
    have he2 : standardEmbedding M ∘ ![c, n, subCode c n] =
        ![(c : M), (n : M), (subCode c n : M)] := by ext i; fin_cases i <;> simp
    rwa [he1, he2] at h
  exact ⟨fun hy ↦ unique_eq_of_existsUnique
      (existsUnique_subCodeFormula_of_models_peanoTheory (M := M) (c : M) (n : M)) hy hM,
    fun hy ↦ hy ▸ hM⟩

end SyntacticCodeFormulas

end FirstOrder.Arithmetic
