module

public import PaperLib.ModelTheory.Decidability.ExistentialTheory
public import PaperLib.ModelTheory.Decidability.PDivisibility

import PaperLib.NumberTheory.Diophantine.DPRM

/-!
# Existential Coding Transfer from `p`-Divisibility Arithmetic

This module establishes the existential-coding undecidability transfer criterion
`FirstOrder.Language.IsExistentiallyUndecidable.of_pDivisibility_coding`: any `L`-structure `M`
over a computable language `L` that existentially defines `(ℕ, 0, 1, +, |_p)` along an injective
map `ι : ℕ → M` (with `|_p` coded at least on positive natural numbers) is existentially
undecidable. As a corollary, we obtain the Pheidas–Denef theorem that `(ℕ, 0, 1, +, |_p)` is
existentially undecidable (and its complete theory is undecidable) for every prime `p`.

It is proved under standard Lean axioms.

## Main declarations

- `FirstOrder.Language.IsExistentiallyUndecidable.of_pDivisibility_coding`: existential coding
  transfer from `(ℕ, 0, 1, +, |_p)` to any `L`-structure `M`.
- `FirstOrder.Language.isExistentiallyUndecidable_nat_pDivisibility`: existential undecidability
  of `(ℕ, 0, 1, +, |_p)` for every prime `p`.
- `FirstOrder.Language.isUndecidable_completeTheory_nat_pDivisibility`: undecidability of the
  complete first-order theory of `(ℕ, 0, 1, +, |_p)` for every prime `p`.

## References

* Leo Gitin, *Undecidability of expansions of Laurent series fields by cyclic discrete
  subgroups*, arXiv:2408.13900 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace FirstOrder

namespace Language
section ExistentialCoding

private def glueVec {M : Type w} {k e : ℕ} (xs : Fin k → M) (ws : Fin e → M)
    (i : Fin (k + e)) : M :=
  if h : i.val < k then xs ⟨i.val, h⟩ else ws ⟨i.val - k, by omega⟩

private lemma glueVec_left {M : Type w} {k e : ℕ} (xs : Fin k → M) (ws : Fin e → M)
    {i : Fin (k + e)} (hi : i.val < k) : glueVec xs ws i = xs ⟨i.val, hi⟩ :=
  dite_eq_left hi

private lemma glueVec_right {M : Type w} {k e : ℕ} (xs : Fin k → M) (ws : Fin e → M)
    {i : Fin (k + e)} (hi : ¬ i.val < k) : glueVec xs ws i = ws ⟨i.val - k, by omega⟩ :=
  dite_eq_right hi

private lemma snoc_lt {M : Type w} {n : ℕ} (xs : Fin n → M) (a : M) {j : Fin (n + 1)}
    (hj : j.val < n) : Fin.snoc (α := fun _ ↦ M) xs a j = xs ⟨j.val, hj⟩ := by
  have heq : j = (⟨j.val, hj⟩ : Fin n).castSucc := by ext; rfl
  conv_lhs => rw [heq]
  exact Fin.snoc_castSucc (α := fun _ ↦ M) a xs ⟨j.val, hj⟩

private lemma snoc_eq_last {M : Type w} {n : ℕ} (xs : Fin n → M) (a : M) {j : Fin (n + 1)}
    (hj : j.val = n) : Fin.snoc (α := fun _ ↦ M) xs a j = a := by
  have heq : j = Fin.last n := by ext; exact hj
  rw [heq, Fin.snoc_last]

private def reindexTerm {L : Language.{u, v}} {m n : ℕ} (g : Fin m → Fin n) :
    L.Term (Empty ⊕ Fin m) → L.Term (Empty ⊕ Fin n) :=
  Term.relabel (Sum.map id g)

private def reindexQF {L : Language.{u, v}} {m n : ℕ} (g : Fin m → Fin n) :
    L.BoundedFormula Empty m → L.BoundedFormula Empty n
  | .falsum => .falsum
  | .equal t₁ t₂ => .equal (reindexTerm g t₁) (reindexTerm g t₂)
  | .rel R ts => .rel R fun i ↦ reindexTerm g (ts i)
  | .imp φ₁ φ₂ => .imp (reindexQF g φ₁) (reindexQF g φ₂)
  | .all _ => .falsum

private lemma isQF_reindexQF {L : Language.{u, v}} {m n : ℕ} (g : Fin m → Fin n)
    {φ : L.BoundedFormula Empty m} (h : φ.IsQF) : (reindexQF g φ).IsQF := by
  induction h with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic ha =>
    cases ha with
    | equal _ _ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
    | rel _ _ => exact (BoundedFormula.IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private lemma realize_reindexTerm {L : Language.{u, v}} {M : Type w} [L.Structure M] {m n : ℕ}
    (g : Fin m → Fin n) (t : L.Term (Empty ⊕ Fin m)) (xs : Fin n → M) :
    (reindexTerm g t).realize (Sum.elim Empty.elim xs) =
      t.realize (Sum.elim Empty.elim (xs ∘ g)) := by
  rw [reindexTerm, Term.realize_relabel]
  congr 1
  ext x
  rcases x with e | _
  · exact e.elim
  · rfl

private lemma realize_reindexQF {L : Language.{u, v}} {M : Type w} [L.Structure M] {m n : ℕ}
    (g : Fin m → Fin n) {φ : L.BoundedFormula Empty m} (h : φ.IsQF) (xs : Fin n → M) :
    (reindexQF g φ).Realize Empty.elim xs ↔ φ.Realize Empty.elim (xs ∘ g) := by
  induction h with
  | falsum => rfl
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      change (reindexTerm g t₁).realize _ = (reindexTerm g t₂).realize _ ↔ _
      simp only [realize_reindexTerm, BoundedFormula.realize_bdEqual]
    | rel R ts =>
      change Structure.RelMap R (fun i ↦ (reindexTerm g (ts i)).realize _) ↔ _
      simp only [realize_reindexTerm, BoundedFormula.realize_rel]
  | imp _ _ ih₁ ih₂ =>
    change ((reindexQF g _).Realize _ _ → (reindexQF g _).Realize _ _) ↔ _
    rw [ih₁, ih₂, BoundedFormula.realize_imp]

private structure PrenexSpec (L : Language.{u, v}) (k : ℕ) where
  numEx : ℕ
  matrix : L.BoundedFormula Empty (k + numEx)
  hqf : matrix.IsQF

private def PrenexSpec.RealizeSpec {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (S : PrenexSpec L k) (xs : Fin k → M) : Prop :=
  ∃ ws : Fin S.numEx → M, S.matrix.Realize Empty.elim (glueVec xs ws)

private def specEx {L : Language.{u, v}} {k : ℕ} (S : PrenexSpec L (k + 1)) : PrenexSpec L k where
  numEx := 1 + S.numEx
  matrix := reindexQF (fun j ↦ ⟨j.val, by omega⟩) S.matrix
  hqf := isQF_reindexQF _ S.hqf

private lemma realizeSpec_specEx {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (S : PrenexSpec L (k + 1)) (xs : Fin k → M) :
    (specEx S).RealizeSpec xs ↔ ∃ a : M, S.RealizeSpec (Fin.snoc xs a) := by
  dsimp [PrenexSpec.RealizeSpec, specEx]
  constructor
  · rintro ⟨ws', h⟩
    rw [realize_reindexQF _ S.hqf] at h
    refine ⟨ws' ⟨0, by omega⟩, fun t ↦ ws' ⟨t.val + 1, by omega⟩, ?_⟩
    convert h using 2; ext j; dsimp
    by_cases h1 : j.val < k
    · rw [glueVec_left xs ws' h1, glueVec_left _ _ (by omega : j.val < k + 1), snoc_lt xs _ h1]
    · by_cases h2 : j.val = k
      · rw [glueVec_right xs ws' h1, glueVec_left _ _ (by omega : j.val < k + 1),
          snoc_eq_last xs _ h2]
        congr 1; ext; dsimp; omega
      · rw [glueVec_right xs ws' h1, glueVec_right _ _ (by omega : ¬ j.val < k + 1)]
        congr 1; ext; dsimp; omega
  · rintro ⟨a, ws, hws⟩
    let ws' : Fin (1 + S.numEx) → M := fun t ↦
      if ht : t.val = 0 then a else ws ⟨t.val - 1, by omega⟩
    refine ⟨ws', (realize_reindexQF _ S.hqf _).mpr ?_⟩
    convert hws using 2; ext j; dsimp
    by_cases h1 : j.val < k
    · rw [glueVec_left xs ws' h1, glueVec_left _ _ (by omega : j.val < k + 1), snoc_lt xs a h1]
    · by_cases h2 : j.val = k
      · rw [glueVec_right xs ws' h1, glueVec_left _ _ (by omega : j.val < k + 1),
          snoc_eq_last xs a h2]
        exact dite_eq_left (by dsimp; omega)
      · rw [glueVec_right xs ws' h1, glueVec_right _ _ (by omega : ¬ j.val < k + 1)]
        dsimp [ws']
        rw [dite_eq_right (by omega : ¬ j.val - k = 0)]
        congr 1

private noncomputable def specOfIsExistential {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {k : ℕ} {φ : L.BoundedFormula Empty k} (hφ : φ.IsExistential) :
    {S : PrenexSpec L k // ∀ xs : Fin k → M, S.RealizeSpec xs ↔ φ.Realize Empty.elim xs} := by
  classical
  suffices hex : ∃ S : PrenexSpec L k,
      ∀ xs : Fin k → M, S.RealizeSpec xs ↔ φ.Realize Empty.elim xs from
    ⟨Classical.choose hex, Classical.choose_spec hex⟩
  induction hφ with
  | @of_isQF n ψ hqf =>
    refine ⟨⟨0, ψ, hqf⟩, fun xs ↦ ⟨fun ⟨ws, h⟩ ↦ ?_, fun h ↦ ⟨Fin.elim0, ?_⟩⟩⟩
    · convert h using 2; ext i; exact (glueVec_left xs ws i.isLt).symm
    · convert h using 2; ext i; exact glueVec_left xs Fin.elim0 i.isLt
  | @ex n ψ _ ih =>
    obtain ⟨S, hS⟩ := ih
    refine ⟨specEx S, fun xs ↦ ?_⟩
    rw [realizeSpec_specEx, BoundedFormula.realize_ex]
    exact exists_congr fun a ↦ hS (Fin.snoc xs a)

private def specEqAt {L : Language.{u, v}} {k : ℕ} (i₁ i₂ : Fin k) : PrenexSpec L k where
  numEx := 0
  matrix := (&(Fin.castAdd 0 i₁) : L.Term (Empty ⊕ Fin (k + 0))).bdEqual (&(Fin.castAdd 0 i₂))
  hqf := (BoundedFormula.IsAtomic.equal _ _).isQF

private lemma realizeSpec_specEqAt {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (i₁ i₂ : Fin k) (xs : Fin k → M) :
    (specEqAt (L := L) i₁ i₂).RealizeSpec xs ↔ xs i₁ = xs i₂ := by
  dsimp [PrenexSpec.RealizeSpec, specEqAt]
  refine ⟨fun ⟨ws, h⟩ ↦ ?_, fun heq ↦ ⟨Fin.elim0, ?_⟩⟩
  · rw [BoundedFormula.realize_bdEqual] at h
    simpa [glueVec_left xs ws i₁.isLt, glueVec_left xs ws i₂.isLt] using h
  · rw [BoundedFormula.realize_bdEqual]
    simpa [glueVec_left xs Fin.elim0 i₁.isLt, glueVec_left xs Fin.elim0 i₂.isLt] using heq

private def specSubst {L : Language.{u, v}} {m k : ℕ} (S : PrenexSpec L m) (f : Fin m → Fin k) :
    PrenexSpec L k where
  numEx := S.numEx
  matrix := reindexQF (fun j ↦
    if hj : j.val < m then ⟨(f ⟨j.val, hj⟩).val, by have := (f ⟨j.val, hj⟩).isLt; omega⟩
    else ⟨k + (j.val - m), by omega⟩) S.matrix
  hqf := isQF_reindexQF _ S.hqf

private lemma realizeSpec_specSubst {L : Language.{u, v}} {M : Type w} [L.Structure M] {m k : ℕ}
    (S : PrenexSpec L m) (f : Fin m → Fin k) (xs : Fin k → M) :
    (specSubst S f).RealizeSpec xs ↔ S.RealizeSpec (xs ∘ f) := by
  dsimp [PrenexSpec.RealizeSpec, specSubst]
  refine exists_congr fun ws ↦ ?_
  rw [realize_reindexQF _ S.hqf]
  suffices heq : (glueVec xs ws ∘ fun j : Fin (m + S.numEx) ↦
      if hj : j.val < m then (⟨(f ⟨j.val, hj⟩).val, by have := (f ⟨j.val, hj⟩).isLt; omega⟩ :
        Fin (k + S.numEx))
      else ⟨k + (j.val - m), by omega⟩) = glueVec (xs ∘ f) ws by rw [heq]
  ext j; dsimp
  by_cases hj : j.val < m
  · simp only [hj, ↓reduceDIte]
    rw [glueVec_left xs ws (f ⟨j.val, hj⟩).isLt, glueVec_left (xs ∘ f) ws hj]; rfl
  · simp only [hj, ↓reduceDIte]
    rw [glueVec_right xs ws (by omega : ¬ k + (j.val - m) < k), glueVec_right (xs ∘ f) ws hj]
    congr 1; ext; dsimp; omega

private def specAnd {L : Language.{u, v}} {k : ℕ} (S₁ S₂ : PrenexSpec L k) : PrenexSpec L k where
  numEx := S₁.numEx + S₂.numEx
  matrix := reindexQF (fun j ↦ ⟨j.val, by omega⟩) S₁.matrix ⊓
    reindexQF (fun j ↦ if hj : j.val < k then ⟨j.val, by omega⟩
      else ⟨k + S₁.numEx + (j.val - k), by omega⟩) S₂.matrix
  hqf := (isQF_reindexQF _ S₁.hqf).inf (isQF_reindexQF _ S₂.hqf)

private lemma realizeSpec_specAnd {L : Language.{u, v}} {M : Type w} [L.Structure M] {k : ℕ}
    (S₁ S₂ : PrenexSpec L k) (xs : Fin k → M) :
    (specAnd S₁ S₂).RealizeSpec xs ↔ S₁.RealizeSpec xs ∧ S₂.RealizeSpec xs := by
  dsimp [PrenexSpec.RealizeSpec, specAnd]
  constructor
  · rintro ⟨ws, h⟩
    rw [BoundedFormula.realize_inf, realize_reindexQF _ S₁.hqf, realize_reindexQF _ S₂.hqf] at h
    refine ⟨⟨fun t ↦ ws ⟨t.val, by omega⟩, ?_⟩, ⟨fun t ↦ ws ⟨S₁.numEx + t.val, by omega⟩, ?_⟩⟩
    · convert h.1 using 2; ext j; dsimp
      by_cases hj : j.val < k
      · rw [glueVec_left xs ws hj, glueVec_left xs _ hj]
      · rw [glueVec_right xs ws hj, glueVec_right xs _ hj]
    · convert h.2 using 2; ext j; dsimp
      by_cases hj : j.val < k
      · simp only [hj, ↓reduceDIte]; rw [glueVec_left xs ws hj, glueVec_left xs _ hj]
      · simp only [hj, ↓reduceDIte]
        rw [glueVec_right xs ws (by omega : ¬ k + S₁.numEx + (j.val - k) < k),
          glueVec_right xs _ hj]
        congr 1; ext; dsimp; omega
  · rintro ⟨⟨ws₁, h₁⟩, ⟨ws₂, h₂⟩⟩
    let ws : Fin (S₁.numEx + S₂.numEx) → M := fun t ↦
      if ht : t.val < S₁.numEx then ws₁ ⟨t.val, ht⟩ else ws₂ ⟨t.val - S₁.numEx, by omega⟩
    refine ⟨ws, ?_⟩
    rw [BoundedFormula.realize_inf, realize_reindexQF _ S₁.hqf, realize_reindexQF _ S₂.hqf]
    refine ⟨?_, ?_⟩
    · convert h₁ using 2; ext j; dsimp
      by_cases hj : j.val < k
      · rw [glueVec_left xs ws hj, glueVec_left xs ws₁ hj]
      · rw [glueVec_right xs ws hj, glueVec_right xs ws₁ hj]
        exact dite_eq_left (by dsimp; omega)
    · convert h₂ using 2; ext j; dsimp
      by_cases hj : j.val < k
      · simp only [hj, ↓reduceDIte]; rw [glueVec_left xs ws hj, glueVec_left xs ws₂ hj]
      · simp only [hj, ↓reduceDIte]
        rw [glueVec_right xs ws (by omega : ¬ k + S₁.numEx + (j.val - k) < k),
          glueVec_right xs ws₂ hj]
        dsimp [ws]
        rw [dite_eq_right (by omega : ¬ k + S₁.numEx + (j.val - k) - k < S₁.numEx)]
        congr 1; ext; dsimp; omega

/-! #### Universal Diophantine `PrenexSpec L 1` from `(0, 1, +, |_p)` -/

private def NRel (L : Language.{u, v}) {M : Type w} [L.Structure M] (ι : ℕ → M)
    (k : ℕ) (P : (Fin k → ℕ) → Prop) : Prop :=
  ∃ S : PrenexSpec L k, ∀ as : Fin k → ℕ, S.RealizeSpec (ι ∘ as) ↔ P as

private def NVal (L : Language.{u, v}) {M : Type w} [L.Structure M] (ι : ℕ → M)
    (k : ℕ) (f : (Fin k → ℕ) → ℕ) : Prop :=
  NRel L ι (k + 1) fun as ↦ as (Fin.last k) = f (Fin.init as)

private lemma exists_undecidable_unary_spec {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {p : ℕ} (hp : p.Prime) {ι : ℕ → M} (hι : Function.Injective ι)
    (Sdom Szero Sone : PrenexSpec L 1) (Sadd : PrenexSpec L 3) (Spdvd : PrenexSpec L 2)
    (hdom : ∀ m : M, Sdom.RealizeSpec ![m] ↔ m ∈ Set.range ι)
    (hzero : ∀ a : ℕ, Szero.RealizeSpec ![ι a] ↔ a = 0)
    (hone : ∀ a : ℕ, Sone.RealizeSpec ![ι a] ↔ a = 1)
    (hadd : ∀ a b c : ℕ, Sadd.RealizeSpec ![ι a, ι b, ι c] ↔ a + b = c)
    (hpdvd : ∀ a b : ℕ, 0 < a → 0 < b → (Spdvd.RealizeSpec ![ι a, ι b] ↔ Nat.PDvd p a b)) :
    ∃ (SP : PrenexSpec L 1) (U : ℕ → Prop),
      ¬ ComputablePred U ∧ ∀ e : ℕ, SP.RealizeSpec ![ι e] ↔ U e := by
  have nrel_iff {k} {P Q : (Fin k → ℕ) → Prop} (hP : NRel L ι k P) (heq : ∀ as, P as ↔ Q as) :
      NRel L ι k Q := let ⟨S, hS⟩ := hP; ⟨S, fun as ↦ (hS as).trans (heq as)⟩
  have nrel_subst {m k} {P : (Fin m → ℕ) → Prop} (hP : NRel L ι m P) (g : Fin m → Fin k) :
      NRel L ι k (fun as ↦ P (as ∘ g)) :=
    let ⟨S, hS⟩ := hP; ⟨specSubst S g, fun as ↦ (realizeSpec_specSubst S g (ι ∘ as)).trans (hS _)⟩
  have nrel_and {k} {P Q : (Fin k → ℕ) → Prop} (hP : NRel L ι k P) (hQ : NRel L ι k Q) :
      NRel L ι k (fun as ↦ P as ∧ Q as) :=
    let ⟨S₁, h₁⟩ := hP; let ⟨S₂, h₂⟩ := hQ
    ⟨specAnd S₁ S₂, fun as ↦ (realizeSpec_specAnd S₁ S₂ _).trans (and_congr (h₁ as) (h₂ as))⟩
  have nrel_ex {k} {P : (Fin (k + 1) → ℕ) → Prop} (hP : NRel L ι (k + 1) P) :
      NRel L ι k (fun as ↦ ∃ a : ℕ, P (Fin.snoc as a)) := by
    obtain ⟨S, hS⟩ := hP
    refine ⟨specEx (specAnd (specSubst Sdom fun _ ↦ Fin.last k) S), fun as ↦ ?_⟩
    rw [realizeSpec_specEx]
    have hsnoc : ∀ a : ℕ, Fin.snoc (ι ∘ as) (ι a) = ι ∘ Fin.snoc as a := by
      intro a; ext j; exact Fin.lastCases (by simp) (fun _ ↦ by simp) j
    constructor
    · rintro ⟨m, hm⟩
      rw [realizeSpec_specAnd, realizeSpec_specSubst] at hm
      have h1 : (Fin.snoc (ι ∘ as) m ∘ fun _ : Fin 1 ↦ Fin.last k) = ![m] := by
        ext i; fin_cases i; simp
      rw [h1, hdom] at hm; obtain ⟨a, rfl⟩ := hm.1
      rw [hsnoc, hS] at hm; exact ⟨a, hm.2⟩
    · rintro ⟨a, ha⟩
      refine ⟨ι a, ?_⟩
      rw [realizeSpec_specAnd, realizeSpec_specSubst]
      have h1 : (Fin.snoc (ι ∘ as) (ι a) ∘ fun _ : Fin 1 ↦ Fin.last k) = ![ι a] := by
        ext i; fin_cases i; simp
      rw [h1, hdom, hsnoc, hS]; exact ⟨⟨a, rfl⟩, ha⟩
  have nval_proj {k} (i : Fin k) : NVal L ι k (fun as ↦ as i) :=
    ⟨specEqAt (Fin.last k) i.castSucc, fun as ↦
      (realizeSpec_specEqAt _ _ (ι ∘ as)).trans hι.eq_iff⟩
  have nval_comp {m k} {f : (Fin m → ℕ) → ℕ} (hf : NVal L ι m f) (g : Fin m → Fin k) :
      NVal L ι k (fun as ↦ f (as ∘ g)) := by
    let g' : Fin (m + 1) → Fin (k + 1) := Fin.lastCases (Fin.last k) (fun i ↦ (g i).castSucc)
    refine nrel_iff (nrel_subst hf g') fun as ↦ ?_
    have h1 : (as ∘ g') (Fin.last m) = as (Fin.last k) := by simp [g']
    have h2 : Fin.init (as ∘ g') = Fin.init as ∘ g := by ext i; simp [Fin.init, g']
    rw [h1, h2]
  have nrel_eq {k} {f g : (Fin k → ℕ) → ℕ} (hf : NVal L ι k f) (hg : NVal L ι k g) :
      NRel L ι k (fun as ↦ f as = g as) :=
    nrel_iff (nrel_ex (nrel_and hf hg)) fun as ↦ by
      simp only [Fin.snoc_last, Fin.init_snoc]
      exact ⟨fun ⟨_, hz1, hz2⟩ ↦ hz1.symm.trans hz2, fun h ↦ ⟨f as, rfl, h⟩⟩
  have nrel_app2 {k} {R : (Fin 2 → ℕ) → Prop} {f g : (Fin k → ℕ) → ℕ}
      (hR : NRel L ι 2 R) (hf : NVal L ι k f) (hg : NVal L ι k g) :
      NRel L ι k (fun as ↦ R ![f as, g as]) := by
    let c2 : Fin k → Fin (k + 1 + 1) := fun i ↦ i.castSucc.castSucc
    refine nrel_iff (nrel_ex (nrel_ex
      (nrel_and
        (nrel_eq (f := fun as ↦ as (Fin.last k).castSucc) (g := fun as ↦ f (as ∘ c2))
          (nval_proj (Fin.last k).castSucc) (nval_comp hf c2))
        (nrel_and
          (nrel_eq (f := fun as ↦ as (Fin.last (k + 1))) (g := fun as ↦ g (as ∘ c2))
            (nval_proj (Fin.last (k + 1))) (nval_comp hg c2))
          (nrel_subst hR ![(Fin.last k).castSucc, Fin.last (k + 1)]))))) fun as ↦ ?_
    have hc2 : ∀ u v, (Fin.snoc (Fin.snoc as u) v ∘ c2) = as := fun _ _ ↦ by ext i; simp [c2]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hc2]
    have heq : (Fin.snoc (Fin.snoc as (f as)) (g as) ∘
        ![(Fin.last k).castSucc, Fin.last (k + 1)]) = ![f as, g as] := by
      ext i; fin_cases i <;> simp
    exact ⟨fun ⟨_, _, rfl, rfl, h⟩ ↦ by rwa [heq] at h,
      fun h ↦ ⟨f as, g as, rfl, rfl, by rwa [heq]⟩⟩
  have nrel_app3 {k} {R : (Fin 3 → ℕ) → Prop} {f g h : (Fin k → ℕ) → ℕ}
      (hR : NRel L ι 3 R) (hf : NVal L ι k f) (hg : NVal L ι k g) (hh : NVal L ι k h) :
      NRel L ι k (fun as ↦ R ![f as, g as, h as]) := by
    let c3 : Fin k → Fin (k + 1 + 1 + 1) := fun i ↦ i.castSucc.castSucc.castSucc
    let i0 : Fin (k + 1 + 1 + 1) := (Fin.last k).castSucc.castSucc
    let i1 : Fin (k + 1 + 1 + 1) := (Fin.last (k + 1)).castSucc
    let i2 : Fin (k + 1 + 1 + 1) := Fin.last (k + 1 + 1)
    refine nrel_iff (nrel_ex (nrel_ex (nrel_ex
      (nrel_and
        (nrel_eq (f := fun as ↦ as i0) (g := fun as ↦ f (as ∘ c3))
          (nval_proj i0) (nval_comp hf c3))
        (nrel_and
          (nrel_eq (f := fun as ↦ as i1) (g := fun as ↦ g (as ∘ c3))
            (nval_proj i1) (nval_comp hg c3))
          (nrel_and
            (nrel_eq (f := fun as ↦ as i2) (g := fun as ↦ h (as ∘ c3))
              (nval_proj i2) (nval_comp hh c3))
            (nrel_subst hR ![i0, i1, i2]))))))) fun as ↦ ?_
    have hc3 : ∀ u v w, (Fin.snoc (Fin.snoc (Fin.snoc as u) v) w ∘ c3) = as :=
      fun _ _ _ ↦ by ext i; simp [c3]
    simp only [i0, i1, i2, Fin.snoc_castSucc, Fin.snoc_last, hc3]
    have heq : (Fin.snoc (Fin.snoc (Fin.snoc as (f as)) (g as)) (h as) ∘ ![i0, i1, i2]) =
        ![f as, g as, h as] := by ext i; fin_cases i <;> simp [i0, i1, i2]
    exact ⟨fun ⟨_, _, _, rfl, rfl, rfl, hr⟩ ↦ by rwa [heq] at hr,
      fun hr ↦ ⟨f as, g as, h as, rfl, rfl, rfl, by rwa [heq]⟩⟩
  have hZero1 : NRel L ι 1 (fun as ↦ as 0 = 0) :=
    ⟨Szero, fun as ↦ by
      have : (ι ∘ as) = ![ι (as 0)] := by ext i; fin_cases i; rfl
      rw [this, hzero]⟩
  have hOne1 : NRel L ι 1 (fun as ↦ as 0 = 1) :=
    ⟨Sone, fun as ↦ by
      have : (ι ∘ as) = ![ι (as 0)] := by ext i; fin_cases i; rfl
      rw [this, hone]⟩
  have hAdd3 : NRel L ι 3 (fun as ↦ as 0 + as 1 = as 2) :=
    ⟨Sadd, fun as ↦ by
      have : (ι ∘ as) = ![ι (as 0), ι (as 1), ι (as 2)] := by ext i; fin_cases i <;> rfl
      rw [this, hadd]⟩
  have nval_add {k} {f g : (Fin k → ℕ) → ℕ} (hf : NVal L ι k f) (hg : NVal L ι k g) :
      NVal L ι k (fun as ↦ f as + g as) :=
    nrel_iff
      (nrel_app3 hAdd3 (nval_comp hf Fin.castSucc) (nval_comp hg Fin.castSucc)
        (nval_proj (Fin.last k)))
      fun _ ↦ eq_comm
  have nval_one {k} : NVal L ι k (fun _ ↦ 1) :=
    nrel_iff (nrel_subst hOne1 ![Fin.last k]) fun _ ↦ Iff.rfl
  have nval_const {k} (c : ℕ) : NVal L ι k (fun _ ↦ c) := by
    induction c with
    | zero => exact nrel_iff (nrel_subst hZero1 ![Fin.last k]) fun _ ↦ Iff.rfl
    | succ c ih => exact nval_add (f := fun _ ↦ c) (g := fun _ ↦ 1) ih nval_one
  have nval_cmul {k} (c : ℕ) {f : (Fin k → ℕ) → ℕ} (hf : NVal L ι k f) :
      NVal L ι k (fun as ↦ c * f as) := by
    induction c with
    | zero => exact nrel_iff (nval_const 0) fun _ ↦ by simp
    | succ c ih =>
      exact nrel_iff (nval_add (f := fun as ↦ c * f as) (g := f) ih hf)
        fun _ ↦ by dsimp; rw [Nat.succ_mul]
  have nrel_le {k} {f g : (Fin k → ℕ) → ℕ} (hf : NVal L ι k f) (hg : NVal L ι k g) :
      NRel L ι k (fun as ↦ f as ≤ g as) := by
    have hsum : NVal L ι (k + 1) (fun as ↦ f (as ∘ Fin.castSucc) + as (Fin.last k)) :=
      nval_add (f := fun as ↦ f (as ∘ Fin.castSucc)) (g := fun as ↦ as (Fin.last k))
        (nval_comp hf Fin.castSucc) (nval_proj (Fin.last k))
    have hge := nrel_eq (f := fun as ↦ f (as ∘ Fin.castSucc) + as (Fin.last k))
      (g := fun as ↦ g (as ∘ Fin.castSucc)) hsum (nval_comp hg Fin.castSucc)
    refine nrel_iff (nrel_ex hge) fun as ↦ ?_
    have hi : ∀ d, (Fin.snoc (α := fun _ ↦ ℕ) as d ∘ Fin.castSucc) = as :=
      fun d ↦ funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ℕ) d as i
    simp only [hi, Fin.snoc_last]
    exact ⟨fun ⟨d, hd⟩ ↦ by omega, fun h ↦ ⟨g as - f as, by omega⟩⟩
  have hRawPDvd : NRel L ι 2 (fun as ↦ Spdvd.RealizeSpec ![ι (as 0), ι (as 1)]) :=
    ⟨Spdvd, fun as ↦ by
      have : (ι ∘ as) = ![ι (as 0), ι (as 1)] := by ext i; fin_cases i <;> rfl
      rw [this]⟩
  have hPosPDvd : NRel L ι 2 (fun as ↦ 1 ≤ as 0 ∧ 1 ≤ as 1 ∧ Nat.PDvd p (as 0) (as 1)) :=
    nrel_iff
      (nrel_and (nrel_le (nval_const 1) (nval_proj 0))
        (nrel_and (nrel_le (nval_const 1) (nval_proj 1)) hRawPDvd))
      fun as ↦ ⟨fun ⟨ha, hb, hr⟩ ↦ ⟨ha, hb, (hpdvd _ _ ha hb).mp hr⟩,
        fun ⟨ha, hb, hp'⟩ ↦ ⟨ha, hb, (hpdvd _ _ ha hb).mpr hp'⟩⟩
  have hPowMul : NRel L ι 3 (fun as ↦ Nat.PDvdPowMul p (as 0) (as 1) (as 2)) := by
    let va := nval_proj (0 : Fin 4); let vu := nval_proj (1 : Fin 4)
    let vz := nval_proj (2 : Fin 4); let vw := nval_proj (3 : Fin 4)
    have hbody := nrel_and (nrel_app2 hPosPDvd (nval_const 1) vu)
      (nrel_and (nrel_app2 hPosPDvd (nval_add (nval_cmul p va) (nval_const 1)) vw)
        (nrel_and (nrel_app2 hPosPDvd (nval_add (nval_cmul p va) (nval_const 2))
            (nval_add vw vu))
          (nrel_eq (f := fun as ↦ as 3) (g := fun as ↦ p * as 2 + as 1)
            vw (nval_add (f := fun as ↦ p * as 2) (g := fun as ↦ as 1)
              (nval_cmul p (f := fun as ↦ as 2) vz) vu))))
    refine nrel_iff (nrel_ex hbody) fun as ↦ ?_
    rw [Nat.pDvdPowMul_def]
    constructor
    · rintro ⟨w, ⟨_, _, hu1⟩, ⟨_, _, hd1⟩, ⟨_, _, hd2⟩, hwz⟩
      exact ⟨hu1, w, hd1, hd2, hwz⟩
    · rintro ⟨hu1, w, hd1, hd2, hwz⟩
      have hu_pos : 1 ≤ as 1 := hu1.pos_of_pos hp.pos Nat.one_pos
      have hw_pos : 1 ≤ w := hd1.pos_of_pos hp.pos (by omega)
      refine ⟨w, ?_⟩
      change ((1 ≤ 1 ∧ 1 ≤ as 1 ∧ Nat.PDvd p 1 (as 1)) ∧
        (1 ≤ p * as 0 + 1 ∧ 1 ≤ w ∧ Nat.PDvd p (p * as 0 + 1) w) ∧
        (1 ≤ p * as 0 + 2 ∧ 1 ≤ w + as 1 ∧ Nat.PDvd p (p * as 0 + 2) (w + as 1)) ∧
        w = p * as 2 + as 1)
      exact ⟨⟨le_rfl, hu_pos, hu1⟩, ⟨by omega, hw_pos, hd1⟩, ⟨by omega, by omega, hd2⟩, hwz⟩
  have hSubEq {k} {fA fu fB fC : (Fin k → ℕ) → ℕ}
      (vA : NVal L ι k fA) (vu : NVal L ι k fu) (vB : NVal L ι k fB) (vC : NVal L ι k fC) :
      NRel L ι k (fun as ↦ ∃ Z, Nat.PDvdPowMul p (fA as) (fu as) Z ∧ Z + fB as = fC as + fA as) :=
    nrel_iff
      (nrel_ex (nrel_and
        (nrel_app3 hPowMul (nval_comp vA Fin.castSucc) (nval_comp vu Fin.castSucc)
          (nval_proj (Fin.last k)))
        (nrel_eq
          (nval_add (f := fun as ↦ as (Fin.last k)) (g := fun as ↦ fB (as ∘ Fin.castSucc))
            (nval_proj (Fin.last k)) (nval_comp vB Fin.castSucc))
          (nval_add (f := fun as ↦ fC (as ∘ Fin.castSucc)) (g := fun as ↦ fA (as ∘ Fin.castSucc))
            (nval_comp vC Fin.castSucc) (nval_comp vA Fin.castSucc)))))
      fun as ↦ by
        refine exists_congr fun Z ↦ ?_
        have hinit : (Fin.snoc (α := fun _ ↦ ℕ) as Z ∘ Fin.castSucc) = as :=
          funext fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ℕ) Z as i
        simp only [hinit, Fin.snoc_last]
        rfl
  have hPow1 {k} {fu : (Fin k → ℕ) → ℕ} (vu : NVal L ι k fu) :
      NRel L ι k (fun as ↦ Nat.PDvd p 1 (fu as)) :=
    nrel_iff (nrel_app2 hPosPDvd (nval_const 1) vu) fun _ ↦
      ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨le_rfl, h.pos_of_pos hp.pos Nat.one_pos, h⟩⟩
  have nrel_exMany : ∀ (m : ℕ) {k : ℕ} {P : (Fin (k + m) → ℕ) → Prop},
      NRel L ι (k + m) P → NRel L ι k (fun as ↦ ∃ ws : Fin m → ℕ, P (glueVec as ws)) := by
    intro m; induction m with
    | zero =>
      intro k P hP
      refine nrel_iff hP fun as ↦ ⟨fun h ↦ ⟨Fin.elim0, ?_⟩, fun ⟨ws, h⟩ ↦ ?_⟩
      · convert h using 2; ext i; exact glueVec_left as Fin.elim0 i.isLt
      · convert h using 2; ext i; exact (glueVec_left as ws i.isLt).symm
    | succ m ih =>
      intro k P hP
      have hcast : k + (m + 1) = (k + 1) + m := by omega
      refine nrel_iff (nrel_ex (ih (nrel_subst hP (Fin.cast hcast)))) fun as ↦ ⟨?_, ?_⟩
      · rintro ⟨a, ws, h⟩
        let ws' : Fin (m + 1) → ℕ := fun t ↦
          if ht : t.val = 0 then a else ws ⟨t.val - 1, by omega⟩
        refine ⟨ws', ?_⟩
        convert h using 2; ext j; dsimp
        by_cases h1 : j.val < k
        · rw [glueVec_left as ws' h1, glueVec_left _ _ (by omega : j.val < k + 1), snoc_lt as a h1]
          rfl
        · by_cases h2 : j.val = k
          · rw [glueVec_right as ws' h1, glueVec_left _ _ (by omega : j.val < k + 1),
              snoc_eq_last as a h2]
            exact dite_eq_left (by dsimp; omega)
          · rw [glueVec_right as ws' h1, glueVec_right _ _ (by omega : ¬ j.val < k + 1)]
            dsimp [ws']; rw [dite_eq_right (by omega : ¬ j.val - k = 0)]
            congr 1
      · rintro ⟨ws', h⟩
        refine ⟨ws' ⟨0, by omega⟩, fun t ↦ ws' ⟨t.val + 1, by omega⟩, ?_⟩
        convert h using 2; ext j; dsimp
        by_cases h1 : j.val < k
        · rw [glueVec_left _ _ (by omega : j.val < k + 1), snoc_lt as _ h1, glueVec_left as ws' h1]
          rfl
        · by_cases h2 : j.val = k
          · rw [glueVec_left _ _ (by omega : j.val < k + 1), snoc_eq_last as _ h2,
              glueVec_right as ws' h1]
            congr 1; ext; dsimp; omega
          · rw [glueVec_right _ _ (by omega : ¬ j.val < k + 1), glueVec_right as ws' h1]
            congr 1; ext; dsimp; omega
  have hChooseTwo : NRel L ι 2 (fun as ↦ Nat.PDvdChooseTwo p (as 0) (as 1)) := by
    let v (i : Fin 16) : NVal L ι 16 (fun as ↦ as i) := nval_proj i
    have hM16 :=
      nrel_and (hPow1 (v 2)) <| nrel_and (nrel_le (nval_const 16) (v 2)) <|
      nrel_and (nrel_le (nval_add (v 0) (nval_const 2)) (v 2)) <|
      nrel_and (hPow1 (v 3)) <| nrel_and (hSubEq (v 4) (v 2) (nval_const 1) (v 3)) <|
      nrel_and (hSubEq (v 5) (v 2) (v 0) (v 4)) <| nrel_and (hPow1 (v 6)) <|
      nrel_and (nrel_le (nval_add (nval_add (v 3) (nval_cmul 2 (v 1))) (nval_const 4)) (v 6)) <|
      nrel_and (nrel_app3 hPowMul (v 6) (v 6) (v 7)) <| nrel_and (hPow1 (v 8)) <|
      nrel_and (nrel_app3 hPowMul (v 8) (v 8) (v 9)) <|
      nrel_and (hSubEq (v 10) (v 6) (nval_const 1) (v 8)) <|
      nrel_and (hSubEq (v 11) (v 7) (nval_const 1) (v 9)) <|
      nrel_and (hSubEq (v 12) (v 6) (v 0) (v 10)) <|
      nrel_and (hSubEq (v 13) (v 7) (v 0) (v 11)) <|
      nrel_and (hSubEq (v 14) (v 6) (v 1) (v 12)) (hSubEq (v 15) (v 7) (v 1) (v 13))
    refine nrel_iff (nrel_exMany 14 hM16) fun as ↦ ?_
    rw [Nat.pDvdChooseTwo_def]
    exact ⟨fun ⟨ws, h⟩ ↦ ⟨glueVec as ws 2, glueVec as ws 3, glueVec as ws 4, glueVec as ws 5,
      glueVec as ws 6, glueVec as ws 7, glueVec as ws 8, glueVec as ws 9,
      glueVec as ws 10, glueVec as ws 11, glueVec as ws 12, glueVec as ws 13,
      glueVec as ws 14, glueVec as ws 15, h⟩,
      fun ⟨u₀, v₀, W₀, T₀, u₁, u₂, v₁, v₂, W₁, W₂, T₁, T₂, R₁, R₂, h⟩ ↦
        ⟨![u₀, v₀, W₀, T₀, u₁, u₂, v₁, v₂, W₁, W₂, T₁, T₂, R₁, R₂], h⟩⟩
  have hMul : NRel L ι 3 (fun as ↦ as 0 * as 1 = as 2) := by
    let v (i : Fin 6) : NVal L ι 6 (fun as ↦ as i) := nval_proj i
    have hM6 := nrel_and (nrel_app2 hChooseTwo (v 0) (v 3)) <|
      nrel_and (nrel_app2 hChooseTwo (v 1) (v 4)) <|
      nrel_and (nrel_app2 hChooseTwo (nval_add (v 0) (v 1)) (v 5))
        (nrel_eq (v 5) (nval_add (nval_add (v 3) (v 4)) (v 2)))
    refine nrel_iff (nrel_exMany 3 hM6) fun as ↦ ?_
    rw [eq_comm, ← Nat.pDvdMulRel_iff hp, Nat.pDvdMulRel_def]
    exact ⟨fun ⟨ws, h⟩ ↦ ⟨glueVec as ws 3, glueVec as ws 4, glueVec as ws 5, h⟩,
      fun ⟨y₁, y₂, y₃, h⟩ ↦ ⟨![y₁, y₂, y₃], h⟩⟩
  have nval_mul {k} {f g : (Fin k → ℕ) → ℕ} (hf : NVal L ι k f) (hg : NVal L ι k g) :
      NVal L ι k (fun as ↦ f as * g as) :=
    nrel_iff
      (nrel_app3 hMul (nval_comp hf Fin.castSucc) (nval_comp hg Fin.castSucc)
        (nval_proj (Fin.last k)))
      fun _ ↦ eq_comm
  obtain ⟨m, P, hP_undec⟩ := MvPolynomial.not_computablePred_exists_eval_nat_eq_zero
  have hPoly : ∀ Q : MvPolynomial (Fin 1 ⊕ Fin m) ℤ,
      ∃ posF negF : (Fin (1 + m) → ℕ) → ℕ, NVal L ι (1 + m) posF ∧ NVal L ι (1 + m) negF ∧
      ∀ as : Fin (1 + m) → ℕ,
        MvPolynomial.eval
          (Sum.elim ![(as ⟨0, by omega⟩ : ℤ)] (fun j : Fin m ↦ (as ⟨1 + j.val, by omega⟩ : ℤ))) Q =
          (posF as : ℤ) - (negF as : ℤ) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c =>
      cases c with
      | ofNat n =>
        exact ⟨fun _ ↦ n, fun _ ↦ 0, nval_const (k := 1 + m) n, nval_const (k := 1 + m) 0,
          fun _ ↦ by simp⟩
      | negSucc n =>
        exact ⟨fun _ ↦ 0, fun _ ↦ n + 1, nval_const (k := 1 + m) 0,
          nval_const (k := 1 + m) (n + 1), fun _ ↦ by simp⟩
    | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨fp, gp, hfp, hgp, hep⟩ := ih₁; obtain ⟨fq, gq, hfq, hgq, heq⟩ := ih₂
      refine ⟨fun as ↦ fp as + fq as, fun as ↦ gp as + gq as,
        nval_add hfp hfq, nval_add hgp hgq, fun as ↦ ?_⟩
      simp only [map_add, hep as, heq as, Nat.cast_add]; ring
    | mul_X q s ih =>
      obtain ⟨fp, gp, hfp, hgp, hep⟩ := ih
      let idx : Fin (1 + m) := match s with
        | .inl _ => ⟨0, by omega⟩
        | .inr j => ⟨1 + j.val, by omega⟩
      have hvx := nval_proj idx
      refine ⟨fun as ↦ fp as * as idx, fun as ↦ gp as * as idx,
        nval_mul hfp hvx, nval_mul hgp hvx, fun as ↦ ?_⟩
      simp only [map_mul, MvPolynomial.eval_X, hep as, Nat.cast_mul]
      have hs_eq : Sum.elim ![(as ⟨0, by omega⟩ : ℤ)]
          (fun j : Fin m ↦ (as ⟨1 + j.val, by omega⟩ : ℤ)) s = (as idx : ℤ) := by
        rcases s with i | _
        · fin_cases i; rfl
        · rfl
      rw [hs_eq]; ring
  obtain ⟨posF, negF, hpos, hneg, heval⟩ := hPoly P
  obtain ⟨SP, hSP⟩ := nrel_exMany m (nrel_eq hpos hneg)
  refine ⟨SP, fun e ↦ ∃ w : Fin m → ℕ,
    MvPolynomial.eval (Sum.elim ![(e : ℤ)] (fun j ↦ (w j : ℤ))) P = 0, hP_undec, fun e ↦ ?_⟩
  have hcomp : (ι ∘ ![e]) = ![ι e] := by ext i; fin_cases i; rfl
  rw [← hcomp, hSP ![e] ]
  refine exists_congr fun ws ↦ ?_
  have hgv0 : glueVec ![e] ws ⟨0, by omega⟩ = e :=
    glueVec_left ![e] ws (i := ⟨0, by omega⟩) Nat.one_pos
  have hgvj : (fun j : Fin m ↦
        (glueVec (M := ℕ) ![e] ws ⟨1 + j.val, Nat.add_lt_add_left j.isLt 1⟩ : ℤ)) =
      fun j : Fin m ↦ (ws j : ℤ) := by
    ext j
    have hge1 : ¬ (⟨1 + j.val, Nat.add_lt_add_left j.isLt 1⟩ : Fin (1 + m)).val < 1 := by
      dsimp; omega
    rw [glueVec_right (M := ℕ) ![e] ws hge1]
    exact congrArg (fun t ↦ (ws t : ℤ)) (Fin.ext (by dsimp; omega))
  have hev := heval (glueVec ![e] ws)
  rw [hgv0, hgvj] at hev
  rw [hev, sub_eq_zero, Nat.cast_inj]

/-! #### Effective numeral compilation for `SP : PrenexSpec L 1` -/

private def instIdx {r e : ℕ} (E base idx : ℕ) (args : Fin r → ℕ) (j : Fin (r + e)) : ℕ :=
  if hj : j.val < r then min (args ⟨j.val, hj⟩) (base - 1)
  else base + idx * E + (j.val - r)

private lemma instIdx_lt {r e E base len idx : ℕ} {args : Fin r → ℕ}
    (hE : e ≤ E) (hbase : 1 ≤ base) (hidx : idx < len) (j : Fin (r + e)) :
    instIdx E base idx args j < base + len * E := by
  dsimp [instIdx]
  by_cases hj : j.val < r
  · rw [dite_eq_left hj]
    have := min_le_right (args ⟨j.val, hj⟩) (base - 1); omega
  · rw [dite_eq_right hj]
    have h2 := Nat.mul_le_mul_right E (show idx + 1 ≤ len from hidx)
    have h3 : (idx + 1) * E = idx * E + E := by ring
    omega

private def instSpec {L : Language.{u, v}} {r : ℕ} (S : PrenexSpec L r)
    (E base len idx : ℕ) (args : Fin r → ℕ) (hE : S.numEx ≤ E) (hbase : 1 ≤ base)
    (hidx : idx < len) : L.BoundedFormula Empty (base + len * E) :=
  reindexQF (fun j ↦ ⟨instIdx E base idx args j, instIdx_lt hE hbase hidx j⟩) S.matrix

private lemma realize_instSpec_sound {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {r : ℕ} (S : PrenexSpec L r) {E base len idx : ℕ} {args : Fin r → ℕ}
    (hE : S.numEx ≤ E) (hbase : 1 ≤ base) (hidx : idx < len)
    (hargs : ∀ i : Fin r, args i < base) {ys : Fin (base + len * E) → M}
    (h : (instSpec S E base len idx args hE hbase hidx).Realize Empty.elim ys) :
    S.RealizeSpec (fun i ↦ ys ⟨args i, by have := hargs i; omega⟩) := by
  dsimp [instSpec] at h; rw [realize_reindexQF _ S.hqf] at h
  have hblk : idx * E + E ≤ len * E := by
    have h2 := Nat.mul_le_mul_right E (show idx + 1 ≤ len from hidx)
    have h3 : (idx + 1) * E = idx * E + E := by ring
    omega
  refine ⟨fun j ↦ ys ⟨base + idx * E + j.val, by omega⟩, ?_⟩
  convert h using 2; ext j; dsimp [instIdx]
  by_cases hj : j.val < r
  · rw [glueVec_left _ _ hj]; congr 1; ext; dsimp
    rw [dite_eq_left hj, min_eq_left (by have := hargs ⟨j.val, hj⟩; omega)]
  · rw [glueVec_right _ _ hj]; congr 1; ext; dsimp
    rw [dite_eq_right hj]

private lemma realize_instSpec_complete {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (m₀ : M) {r : ℕ} (S : PrenexSpec L r) {E base len idx : ℕ} {args : Fin r → ℕ}
    (hE : S.numEx ≤ E) (hbase : 1 ≤ base) (hidx : idx < len)
    (hargs : ∀ i : Fin r, args i < base) {xs : Fin r → M} (hx : S.RealizeSpec xs) :
    ∃ w : Fin E → M, ∀ ys : Fin (base + len * E) → M,
      (∀ i : Fin r, ys ⟨args i, by have := hargs i; omega⟩ = xs i) →
      (∀ t : Fin E, ys ⟨base + idx * E + t.val, by
        have h2 := Nat.mul_le_mul_right E (show idx + 1 ≤ len from hidx)
        have h3 : (idx + 1) * E = idx * E + E := by ring
        omega⟩ = w t) →
      (instSpec S E base len idx args hE hbase hidx).Realize Empty.elim ys := by
  obtain ⟨ws, hws⟩ := hx
  refine ⟨fun t ↦ if ht : t.val < S.numEx then ws ⟨t.val, ht⟩ else m₀, fun ys hya hyb ↦ ?_⟩
  dsimp [instSpec]; rw [realize_reindexQF _ S.hqf]
  convert hws using 2; ext j; dsimp
  by_cases hj : j.val < r
  · rw [glueVec_left xs ws hj, ← hya ⟨j.val, hj⟩]; congr 1; ext; dsimp [instIdx]
    rw [dite_eq_left hj, min_eq_left (by have := hargs ⟨j.val, hj⟩; omega)]
  · rw [glueVec_right xs ws hj]
    have hr := hyb ⟨j.val - r, by omega⟩; dsimp at hr
    have heq_idx : (⟨instIdx E base idx args j, instIdx_lt hE hbase hidx j⟩ :
        Fin (base + len * E)) = ⟨base + idx * E + (j.val - r), by
          have h2 := Nat.mul_le_mul_right E (show idx + 1 ≤ len from hidx)
          have h3 : (idx + 1) * E = idx * E + E := by ring
          omega⟩ := by ext; dsimp [instIdx]; rw [dite_eq_right hj]
    rw [heq_idx, hr, dite_eq_left (by omega : j.val - r < S.numEx)]

private lemma isQF_foldr_inf {L : Language.{u, v}} {k : ℕ}
    (l : List (L.BoundedFormula Empty k)) (hl : ∀ φ ∈ l, φ.IsQF) :
    (l.foldr (· ⊓ ·) ⊤).IsQF := by
  induction l with
  | nil => exact BoundedFormula.IsQF.top
  | cons φ s ih =>
    exact (hl φ (List.mem_cons_self ..)).inf (ih fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ))

private lemma isExistential_exs_of_isExistential {L : Language.{u, v}} :
    ∀ {k : ℕ} {φ : L.BoundedFormula Empty k}, φ.IsExistential → (φ.exs : L.Sentence).IsExistential
  | 0, _, h => h
  | _ + 1, φ, h => by rw [BoundedFormula.exs]; exact isExistential_exs_of_isExistential h.ex

private lemma sentence_realize_exs {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} (φ : L.BoundedFormula Empty n) :
    M ⊨ (φ.exs : L.Sentence) ↔ ∃ ys : Fin n → M, φ.Realize Empty.elim ys := by
  rw [Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_exs]

private lemma encodeBoundedFormula_exs' {L : Language.{0, 0}} [ComputableLanguage L] :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n),
      encodeBoundedFormula φ.exs = exCode^[n] (encodeBoundedFormula φ)
  | 0, _ => rfl
  | _ + 1, φ => by
    rw [BoundedFormula.exs, encodeBoundedFormula_exs' φ.ex, encodeBoundedFormula_ex,
      Function.iterate_succ_apply]

private lemma encodeBoundedFormula_foldr_inf {L : Language.{0, 0}} [ComputableLanguage L] {k : ℕ}
    (l : List (L.BoundedFormula Empty k)) :
    encodeBoundedFormula (l.foldr (· ⊓ ·) ⊤) =
      (l.map encodeBoundedFormula).foldr andCode topCode := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons, List.map_cons, encodeBoundedFormula_inf, ih]

private lemma primrec_min' : Primrec₂ (min : ℕ → ℕ → ℕ) :=
  (Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.fst Primrec.snd).to₂.of_eq
    fun a b ↦ by
      dsimp; split_ifs with hab
      · exact (min_eq_left hab).symm
      · exact (min_eq_right (Nat.le_of_not_ge hab)).symm

private lemma primrec_list_ofFn {α : Type*} [Primcodable α] :
    ∀ {l : ℕ} (f : Fin l → α → ℕ), (∀ j, Primrec (f j)) →
      Primrec fun a : α ↦ List.ofFn fun j : Fin l ↦ f j a
  | 0, _, _ => (Primrec.const []).of_eq fun _ ↦ by simp
  | _ + 1, f, hf =>
    (Primrec.list_cons.comp (hf 0)
      (primrec_list_ofFn (fun j ↦ f j.succ) (fun j ↦ hf j.succ))).of_eq fun a ↦
        (List.ofFn_succ (f := fun j ↦ f j a)).symm

private lemma primrec_encodeTerm_reindexTerm {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Primcodable α] {m : ℕ} (t : L.Term (Empty ⊕ Fin m)) (N : α → ℕ)
    (idx : Fin m → α → ℕ) (hidx : ∀ i, Primrec (idx i)) (hlt : ∀ i a, idx i a < N a) :
    Primrec fun a : α ↦ encodeTerm (reindexTerm (fun i ↦ ⟨idx i a, hlt i a⟩) t) := by
  induction t with
  | var x =>
    rcases x with e | i
    · exact e.elim
    · exact (primrec_varCode.comp
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (hidx i)))).of_eq fun _ ↦ rfl
  | @func l fn ts ih =>
    have hlist := primrec_list_ofFn
      (fun j a ↦ encodeTerm (reindexTerm (fun i ↦ ⟨idx i a, hlt i a⟩) (ts j))) ih
    exact (primrec_funcCode.comp
      ((Primrec.const (l, ComputableLanguage.encodeFunc fn)).pair
        (Primrec.encode.comp hlist))).of_eq fun _ ↦ rfl

private lemma primrec_encodeBoundedFormula_reindexQF {L : Language.{0, 0}} [ComputableLanguage L]
    {α : Type*} [Primcodable α] {m : ℕ} {φ : L.BoundedFormula Empty m} (hφ : φ.IsQF)
    (N : α → ℕ) (idx : Fin m → α → ℕ) (hidx : ∀ i, Primrec (idx i))
    (hlt : ∀ i a, idx i a < N a) :
    Primrec fun a : α ↦ encodeBoundedFormula (reindexQF (fun i ↦ ⟨idx i a, hlt i a⟩) φ) := by
  induction hφ with
  | falsum => exact (Primrec.const falsumCode).of_eq fun _ ↦ rfl
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ =>
      exact (primrec₂_equalCode.comp (primrec_encodeTerm_reindexTerm t₁ N idx hidx hlt)
        (primrec_encodeTerm_reindexTerm t₂ N idx hidx hlt)).of_eq fun _ ↦ rfl
    | @rel l R ts =>
      have hlist := primrec_list_ofFn
        (fun j a ↦ encodeTerm (reindexTerm (fun i ↦ ⟨idx i a, hlt i a⟩) (ts j)))
        (fun j ↦ primrec_encodeTerm_reindexTerm (ts j) N idx hidx hlt)
      exact (primrec_relCode.comp ((Primrec.const (l, ComputableLanguage.encodeRel R)).pair
        (Primrec.encode.comp hlist))).of_eq fun _ ↦ rfl
  | imp _ _ ih₁ ih₂ => exact (primrec₂_impCode.comp ih₁ ih₂).of_eq fun _ ↦ rfl

/-- **Existential Coding Transfer from `p`-Divisibility Arithmetic**: let `L` be a computable
first-order language, let `M` be an `L`-structure, let `p` be prime, and let `ι : ℕ → M` be
injective. If `Set.range ι`, `ι 0`, `ι 1`, addition on `ℕ`, and `Nat.PDvd p` on positive natural
numbers are existentially definable along `ι`, then `M` is existentially undecidable. -/
theorem IsExistentiallyUndecidable.of_pDivisibility_coding
    {L : Language.{0, 0}} [ComputableLanguage L] {M : Type w} [L.Structure M]
    {p : ℕ} (hp : p.Prime) {ι : ℕ → M} (hι : Function.Injective ι)
    (φ_dom : L.BoundedFormula Empty 1) (hdom_ex : φ_dom.IsExistential)
    (hdom : ∀ m : M, φ_dom.Realize Empty.elim ![m] ↔ m ∈ Set.range ι)
    (φ_zero : L.BoundedFormula Empty 1) (hzero_ex : φ_zero.IsExistential)
    (hzero : ∀ m : M, φ_zero.Realize Empty.elim ![m] ↔ m = ι 0)
    (φ_one : L.BoundedFormula Empty 1) (hone_ex : φ_one.IsExistential)
    (hone : ∀ m : M, φ_one.Realize Empty.elim ![m] ↔ m = ι 1)
    (φ_add : L.BoundedFormula Empty 3) (hadd_ex : φ_add.IsExistential)
    (hadd : ∀ a b c : ℕ, φ_add.Realize Empty.elim ![ι a, ι b, ι c] ↔ a + b = c)
    (φ_pdvd : L.BoundedFormula Empty 2) (hpdvd_ex : φ_pdvd.IsExistential)
    (hpdvd : ∀ a b : ℕ, 0 < a → 0 < b →
      (φ_pdvd.Realize Empty.elim ![ι a, ι b] ↔ Nat.PDvd p a b)) :
    L.IsExistentiallyUndecidable M := by
  classical
  let pDom := specOfIsExistential (M := M) hdom_ex
  let pZero := specOfIsExistential (M := M) hzero_ex
  let pOne := specOfIsExistential (M := M) hone_ex
  let pAdd := specOfIsExistential (M := M) hadd_ex
  let pPDvd := specOfIsExistential (M := M) hpdvd_ex
  let Sdom := pDom.val; let Szero := pZero.val; let Sone := pOne.val
  let Sadd := pAdd.val; let Spdvd := pPDvd.val
  have hSdom : ∀ m : M, Sdom.RealizeSpec ![m] ↔ m ∈ Set.range ι :=
    fun m ↦ (pDom.property ![m]).trans (hdom m)
  have hSzero : ∀ a : ℕ, Szero.RealizeSpec ![ι a] ↔ a = 0 :=
    fun a ↦ (pZero.property ![ι a]).trans ((hzero (ι a)).trans hι.eq_iff)
  have hSone : ∀ a : ℕ, Sone.RealizeSpec ![ι a] ↔ a = 1 :=
    fun a ↦ (pOne.property ![ι a]).trans ((hone (ι a)).trans hι.eq_iff)
  have hSadd : ∀ a b c : ℕ, Sadd.RealizeSpec ![ι a, ι b, ι c] ↔ a + b = c :=
    fun a b c ↦ (pAdd.property ![ι a, ι b, ι c]).trans (hadd a b c)
  have hSpdvd : ∀ a b : ℕ, 0 < a → 0 < b → (Spdvd.RealizeSpec ![ι a, ι b] ↔ Nat.PDvd p a b) :=
    fun a b ha hb ↦ (pPDvd.property ![ι a, ι b]).trans (hpdvd a b ha hb)
  have hexU := exists_undecidable_unary_spec hp hι Sdom Szero Sone Sadd Spdvd
    hSdom hSzero hSone hSadd hSpdvd
  let SP : PrenexSpec L 1 := Classical.choose hexU
  let U : ℕ → Prop := Classical.choose (Classical.choose_spec hexU)
  have hU_spec := Classical.choose_spec (Classical.choose_spec hexU)
  have hU_undec : ¬ ComputablePred U := hU_spec.1
  have hSP : ∀ e : ℕ, SP.RealizeSpec ![ι e] ↔ U e := hU_spec.2
  let E := max (max Sdom.numEx Szero.numEx) (max Sone.numEx (max Sadd.numEx SP.numEx))
  have hEd : Sdom.numEx ≤ E := le_trans (le_max_left _ _) (le_max_left _ _)
  have hEz : Szero.numEx ≤ E := le_trans (le_max_right _ _) (le_max_left _ _)
  have hEo : Sone.numEx ≤ E := le_trans (le_max_left _ _) (le_max_right _ _)
  have hEa : Sadd.numEx ≤ E :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hEP : SP.numEx ≤ E :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  let mkBlock (e idx : ℕ) : L.BoundedFormula Empty ((e + 2) + (2 * e + 5) * E) :=
    if idx = 0 then instSpec Sone E (e + 2) (2 * e + 5) 0 (fun _ ↦ 0) hEo (by omega) (by omega)
    else if idx = 1 then
      instSpec Szero E (e + 2) (2 * e + 5) 1 (fun _ ↦ 1) hEz (by omega) (by omega)
    else if idx = 2 then
      instSpec SP E (e + 2) (2 * e + 5) 2 (fun _ ↦ e + 1) hEP (by omega) (by omega)
    else if h3 : idx < e + 5 then
      instSpec Sdom E (e + 2) (2 * e + 5) idx (fun _ ↦ idx - 3) hEd (by omega) (by omega)
    else if h4 : idx < 2 * e + 5 then
      instSpec Sadd E (e + 2) (2 * e + 5) idx
        (fun i ↦ (![1 + (idx - (e + 5)), 0, 2 + (idx - (e + 5))] : Fin 3 → ℕ) i)
        hEa (by omega) h4
    else .falsum
  have hqf_mkBlock : ∀ e idx, (mkBlock e idx).IsQF := by
    intro e idx; dsimp [mkBlock, instSpec]; split_ifs
    · exact isQF_reindexQF _ Sone.hqf
    · exact isQF_reindexQF _ Szero.hqf
    · exact isQF_reindexQF _ SP.hqf
    · exact isQF_reindexQF _ Sdom.hqf
    · exact isQF_reindexQF _ Sadd.hqf
    · exact BoundedFormula.IsQF.falsum
  let formsOf (e : ℕ) : List (L.BoundedFormula Empty ((e + 2) + (2 * e + 5) * E)) :=
    (List.range (2 * e + 5)).map (mkBlock e)
  let sentenceOf (e : ℕ) : L.Sentence := ((formsOf e).foldr (· ⊓ ·) ⊤).exs
  have hsent_ex : ∀ e, (sentenceOf e).IsExistential := fun e ↦
    isExistential_exs_of_isExistential
      (isQF_foldr_inf _ fun _ hφ ↦ by
        rw [List.mem_map] at hφ; obtain ⟨idx, _, rfl⟩ := hφ; exact hqf_mkBlock e idx).isExistential
  have hprim_inst : ∀ {r : ℕ} (S : PrenexSpec L r) (hE : S.numEx ≤ E)
      (fidx : ℕ × ℕ → ℕ) (hfidx : Primrec fidx) (hidx_lt : ∀ p : ℕ × ℕ, fidx p < 2 * p.1 + 5)
      (fargs : Fin r → ℕ × ℕ → ℕ) (hfargs : ∀ i, Primrec (fargs i)),
      Primrec fun p : ℕ × ℕ ↦ encodeBoundedFormula
        (instSpec S E (p.1 + 2) (2 * p.1 + 5) (fidx p) (fun i ↦ fargs i p) hE
          (by omega) (hidx_lt p)) := by
    intro r S hE fidx hfidx hidx_lt fargs hfargs
    have hbd1 : Primrec fun p : ℕ × ℕ ↦ (p.1 + 2) - 1 := Primrec.succ.comp Primrec.fst
    have hexOff : Primrec fun p : ℕ × ℕ ↦ (p.1 + 2) + fidx p * E :=
      Primrec.nat_add.comp (Primrec.succ.comp (Primrec.succ.comp Primrec.fst))
        (Primrec.nat_mul.comp hfidx (Primrec.const E))
    exact primrec_encodeBoundedFormula_reindexQF S.hqf
      (fun p ↦ (p.1 + 2) + (2 * p.1 + 5) * E)
      (fun j p ↦ instIdx E (p.1 + 2) (fidx p) (fun i ↦ fargs i p) j)
      (fun j ↦ by
        by_cases hj : j.val < r
        · exact (primrec_min'.comp (hfargs ⟨j.val, hj⟩) hbd1).of_eq fun p ↦ by
            dsimp [instIdx]; rw [dite_eq_left hj]
        · exact (Primrec.nat_add.comp hexOff (Primrec.const (j.val - r))).of_eq fun p ↦ by
            dsimp [instIdx]; rw [dite_eq_right hj])
      (fun j p ↦ instIdx_lt hE (by omega) (hidx_lt p) j)
  have hprim_mkBlock : Primrec₂ fun e idx ↦ encodeBoundedFormula (mkBlock e idx) := by
    have he := Primrec.fst (α := ℕ) (β := ℕ)
    have hidx := Primrec.snd (α := ℕ) (β := ℕ)
    have he5 := Primrec.nat_add.comp he (Primrec.const 5)
    have h2e5 := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) he) (Primrec.const 5)
    have hp0 := hprim_inst Sone hEo (fun _ ↦ 0) (Primrec.const 0) (fun _ ↦ by omega)
      (fun _ _ ↦ 0) (fun _ ↦ Primrec.const 0)
    have hp1 := hprim_inst Szero hEz (fun _ ↦ 1) (Primrec.const 1) (fun _ ↦ by omega)
      (fun _ _ ↦ 1) (fun _ ↦ Primrec.const 1)
    have hp2 := hprim_inst SP hEP (fun _ ↦ 2) (Primrec.const 2) (fun _ ↦ by omega)
      (fun _ p ↦ p.1 + 1) (fun _ ↦ Primrec.succ.comp he)
    let fidx3 (p : ℕ × ℕ) : ℕ := min p.2 (p.1 + 4)
    have hfidx3 : Primrec fidx3 :=
      primrec_min'.comp hidx (Primrec.nat_add.comp he (Primrec.const 4))
    have hp3 := hprim_inst Sdom hEd fidx3 hfidx3
      (fun p ↦ by have := min_le_right p.2 (p.1 + 4); dsimp [fidx3]; omega)
      (fun _ p ↦ p.2 - 3) (fun _ ↦ Primrec.nat_sub.comp hidx (Primrec.const 3))
    let fidx4 (p : ℕ × ℕ) : ℕ := min p.2 (2 * p.1 + 4)
    have hfidx4 : Primrec fidx4 := primrec_min'.comp hidx
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) he) (Primrec.const 4))
    have hj4 : Primrec fun p : ℕ × ℕ ↦ p.2 - (p.1 + 5) := Primrec.nat_sub.comp hidx he5
    have hp4 := hprim_inst Sadd hEa fidx4 hfidx4
      (fun p ↦ by have := min_le_right p.2 (2 * p.1 + 4); dsimp [fidx4]; omega)
      (fun i p ↦ (![1 + (p.2 - (p.1 + 5)), 0, 2 + (p.2 - (p.1 + 5))] : Fin 3 → ℕ) i)
      (fun i ↦ by
        fin_cases i
        · exact Primrec.nat_add.comp (Primrec.const 1) hj4
        · exact Primrec.const 0
        · exact Primrec.nat_add.comp (Primrec.const 2) hj4)
    refine (Primrec.ite (Primrec.eq.comp hidx (Primrec.const 0)) hp0
      (Primrec.ite (Primrec.eq.comp hidx (Primrec.const 1)) hp1
        (Primrec.ite (Primrec.eq.comp hidx (Primrec.const 2)) hp2
          (Primrec.ite (Primrec.nat_lt.comp hidx he5) hp3
            (Primrec.ite (Primrec.nat_lt.comp hidx h2e5) hp4
              (Primrec.const falsumCode)))))).to₂.of_eq fun e idx ↦ ?_
    dsimp [mkBlock]
    by_cases h0 : idx = 0
    · subst h0; simp
    · by_cases h1 : idx = 1
      · subst h1; simp
      · by_cases h2 : idx = 2
        · subst h2; simp
        · by_cases h3 : idx < e + 5
          · have hm : min idx (e + 4) = idx := min_eq_left (by omega)
            simp only [h0, h1, h2, h3, ↓reduceDIte, ↓reduceIte, fidx3]
            congr 2
          · by_cases h4 : idx < 2 * e + 5
            · have hm : min idx (2 * e + 4) = idx := min_eq_left (by omega)
              simp only [h0, h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte, fidx4]
              congr 2
            · simp [h0, h1, h2, h3, h4]
  have hprim_sent : Primrec fun e : ℕ ↦ encodeSentence (sentenceOf e) := by
    have h2e5 : Primrec fun e : ℕ ↦ 2 * e + 5 :=
      Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 5)
    have htot : Primrec fun e : ℕ ↦ (e + 2) + (2 * e + 5) * E :=
      Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2))
        (Primrec.nat_mul.comp h2e5 (Primrec.const E))
    have hmapped : Primrec fun e : ℕ ↦
        (List.range (2 * e + 5)).map fun idx ↦ encodeBoundedFormula (mkBlock e idx) :=
      Primrec.list_map (Primrec.list_range.comp h2e5) hprim_mkBlock
    have hbody := Primrec.list_foldr hmapped (Primrec.const topCode)
      (primrec₂_andCode.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
    refine (Primrec.nat_iterate htot hbody (primrec_exCode.comp Primrec.snd).to₂).of_eq fun e ↦ ?_
    dsimp only [sentenceOf, formsOf, encodeSentence_def, encodeFormula_def]
    rw [encodeBoundedFormula_exs', encodeBoundedFormula_foldr_inf, List.map_map]; rfl
  refine IsExistentiallyUndecidable.of_computable_reduction hU_undec sentenceOf hprim_sent.to_comp
    hsent_ex fun e ↦ ?_
  rw [← hSP e]; dsimp only [sentenceOf]; rw [sentence_realize_exs]
  constructor
  · rintro ⟨ys, hys⟩
    rw [BoundedFormula.realize_foldr_inf] at hys
    have hblk : ∀ idx < 2 * e + 5, (mkBlock e idx).Realize Empty.elim ys := fun idx hidx ↦
      hys _ (List.mem_map_of_mem (List.mem_range.mpr hidx))
    have hdom_ys : ∀ u (hu : u < e + 2), ys ⟨u, by omega⟩ ∈ Set.range ι := by
      intro u hu
      have hr := hblk (u + 3) (by omega)
      dsimp [mkBlock] at hr
      have h3 : u + 3 < e + 5 := by omega
      simp only [h3, ↓reduceDIte, show u + 3 - 3 = u by omega] at hr
      have hs := realize_instSpec_sound Sdom hEd (by omega) (by omega) (fun _ ↦ hu) hr
      have hm : (fun _ : Fin 1 ↦ ys ⟨u, by omega⟩) = ![ys ⟨u, by omega⟩] := by
        ext i; fin_cases i; rfl
      rw [hm, hSdom] at hs; exact hs
    let vals (u : ℕ) : ℕ := if hu : u < e + 2 then Classical.choose (hdom_ys u hu) else 0
    have hvals : ∀ u (hu : u < e + 2), ys ⟨u, by omega⟩ = ι (vals u) := by
      intro u hu; dsimp [vals]; rw [dite_eq_left hu]
      exact (Classical.choose_spec (hdom_ys u hu)).symm
    have hv0 : vals 0 = 1 := by
      have hr := hblk 0 (by omega); dsimp [mkBlock] at hr
      have hs := realize_instSpec_sound Sone hEo (by omega) (by omega) (fun _ ↦ by omega) hr
      have hm : (fun _ : Fin 1 ↦ ys ⟨0, by omega⟩) = ![ι (vals 0)] := by
        ext i; fin_cases i; exact hvals 0 (by omega)
      rw [hm, hSone] at hs; exact hs
    have hv1 : vals 1 = 0 := by
      have hr := hblk 1 (by omega)
      dsimp [mkBlock] at hr
      have hs := realize_instSpec_sound Szero hEz (by omega) (by omega) (fun _ ↦ by omega) hr
      have hm : (fun _ : Fin 1 ↦ ys ⟨1, by omega⟩) = ![ι (vals 1)] := by
        ext i; fin_cases i; exact hvals 1 (by omega)
      rw [hm, hSzero] at hs; exact hs
    have hv_chain : ∀ j ≤ e, vals (1 + j) = j := by
      intro j hj; induction j with
      | zero => exact hv1
      | succ j ih =>
        have hr := hblk ((e + 5) + j) (by omega)
        dsimp [mkBlock] at hr
        have n0 : (e + 5) + j ≠ 0 := by omega
        have n1 : (e + 5) + j ≠ 1 := by omega
        have n2 : (e + 5) + j ≠ 2 := by omega
        have n3 : ¬ ((e + 5) + j < e + 5) := by omega
        have h4 : (e + 5) + j < 2 * e + 5 := by omega
        simp only [n0, n1, n2, n3, h4, ↓reduceDIte, ↓reduceIte,
          show (e + 5) + j - (e + 5) = j by omega] at hr
        have hs := realize_instSpec_sound Sadd hEa (by omega) h4
          (fun i ↦ by fin_cases i <;> (dsimp; omega)) hr
        have hm : (fun i : Fin 3 ↦ ys ⟨(![1 + j, 0, 2 + j] : Fin 3 → ℕ) i, by
            fin_cases i <;> (dsimp; omega)⟩) =
            ![ι (vals (1 + j)), ι (vals 0), ι (vals (2 + j))] := by
          ext i; fin_cases i
          · exact hvals (1 + j) (by omega)
          · exact hvals 0 (by omega)
          · exact hvals (2 + j) (by omega)
        rw [hm, hSadd, ih (by omega), hv0, show 2 + j = 1 + (j + 1) by omega] at hs
        exact hs.symm
    have hrP := hblk 2 (by omega)
    dsimp [mkBlock] at hrP
    have hsP := realize_instSpec_sound SP hEP (by omega) (by omega) (fun _ ↦ by omega) hrP
    have hmP : (fun _ : Fin 1 ↦ ys ⟨e + 1, by omega⟩) = ![ι e] := by
      ext i; fin_cases i; dsimp
      rw [hvals (e + 1) (by omega), show e + 1 = 1 + e by omega, hv_chain e le_rfl]
    rwa [hmP] at hsP
  · intro hPe
    let bval (u : ℕ) : ℕ := if u = 0 then 1 else u - 1
    have hex_blk : ∀ i : Fin (2 * e + 5), ∃ w : Fin E → M,
        ∀ ys : Fin ((e + 2) + (2 * e + 5) * E) → M,
          (∀ u (hu : u < e + 2), ys ⟨u, by omega⟩ = ι (bval u)) →
          (∀ t : Fin E, ys ⟨(e + 2) + i.val * E + t.val, by
            have h2 := Nat.mul_le_mul_right E (show i.val + 1 ≤ 2 * e + 5 from i.isLt)
            have h3 : (i.val + 1) * E = i.val * E + E := by ring
            omega⟩ = w t) →
          (mkBlock e i.val).Realize Empty.elim ys := by
      intro i
      by_cases h0 : i.val = 0
      · obtain ⟨w, hw⟩ := realize_instSpec_complete (ι 0) Sone hEo (base := e + 2)
          (len := 2 * e + 5) (idx := 0) (args := fun _ ↦ 0) (by omega) (by omega)
          (fun _ ↦ by omega) ((hSone 1).mpr rfl)
        refine ⟨w, fun ys hb hbk ↦ ?_⟩
        dsimp [mkBlock]; simp only [h0, ↓reduceIte]
        exact hw ys (fun k ↦ by fin_cases k; exact hb 0 (by omega))
          (fun t ↦ by simpa [h0] using hbk t)
      · by_cases h1 : i.val = 1
        · obtain ⟨w, hw⟩ := realize_instSpec_complete (ι 0) Szero hEz (base := e + 2)
            (len := 2 * e + 5) (idx := 1) (args := fun _ ↦ 1) (by omega) (by omega)
            (fun _ ↦ by omega) ((hSzero 0).mpr rfl)
          refine ⟨w, fun ys hb hbk ↦ ?_⟩
          dsimp [mkBlock]; simp only [h1, Nat.one_ne_zero, ↓reduceIte]
          exact hw ys (fun k ↦ by fin_cases k; exact hb 1 (by omega))
            (fun t ↦ by simpa [h1] using hbk t)
        · by_cases h2 : i.val = 2
          · obtain ⟨w, hw⟩ := realize_instSpec_complete (ι 0) SP hEP (base := e + 2)
              (len := 2 * e + 5) (idx := 2) (args := fun _ ↦ e + 1) (by omega) (by omega)
              (fun _ ↦ by omega) hPe
            refine ⟨w, fun ys hb hbk ↦ ?_⟩
            dsimp [mkBlock]; simp only [h2, Nat.reduceEqDiff, ↓reduceIte]
            exact hw ys (fun k ↦ by fin_cases k; simpa [bval] using hb (e + 1) (by omega))
              (fun t ↦ by simpa [h2] using hbk t)
          · by_cases h3 : i.val < e + 5
            · have hu : i.val - 3 < e + 2 := by omega
              obtain ⟨w, hw⟩ := realize_instSpec_complete (ι 0) Sdom hEd (base := e + 2)
                (len := 2 * e + 5) (idx := i.val) (args := fun _ ↦ i.val - 3) (by omega) i.isLt
                (fun _ ↦ hu) ((hSdom (ι (bval (i.val - 3)))).mpr ⟨bval (i.val - 3), rfl⟩)
              refine ⟨w, fun ys hb hbk ↦ ?_⟩
              dsimp [mkBlock]; simp only [h0, h1, h2, h3, ↓reduceDIte, ↓reduceIte]
              exact hw ys (fun k ↦ by fin_cases k; exact hb _ hu) hbk
            · have h4 : i.val < 2 * e + 5 := i.isLt
              set j := i.val - (e + 5)
              obtain ⟨w, hw⟩ := realize_instSpec_complete (ι 0) Sadd hEa (base := e + 2)
                (len := 2 * e + 5) (idx := i.val)
                (args := fun k ↦ (![1 + j, 0, 2 + j] : Fin 3 → ℕ) k) (by omega) h4
                (fun k ↦ by fin_cases k <;> (dsimp; omega)) ((hSadd j 1 (j + 1)).mpr rfl)
              refine ⟨w, fun ys hb hbk ↦ ?_⟩
              dsimp [mkBlock]; simp only [h0, h1, h2, h3, h4, ↓reduceDIte, ↓reduceIte]
              exact hw ys (fun k ↦ by
                fin_cases k
                · simpa [bval] using hb (1 + j) (by omega)
                · simpa [bval] using hb 0 (by omega)
                · simpa [bval, show 2 + j - 1 = j + 1 by omega] using hb (2 + j) (by omega)) hbk
    choose wblk hwblk using hex_blk
    let ys : Fin ((e + 2) + (2 * e + 5) * E) → M := fun j ↦
      if hj : j.val < e + 2 then ι (bval j.val)
      else if hE0 : E = 0 then ι 0
      else
        have hEp : 0 < E := Nat.pos_of_ne_zero hE0
        let off := j.val - (e + 2)
        have hdiv : off / E < 2 * e + 5 := (Nat.div_lt_iff_lt_mul hEp).mpr (by omega)
        wblk ⟨off / E, hdiv⟩ ⟨off % E, Nat.mod_lt off hEp⟩
    refine ⟨ys, ?_⟩
    rw [BoundedFormula.realize_foldr_inf]
    intro φ hφ; rw [List.mem_map] at hφ; obtain ⟨idx, hmem, rfl⟩ := hφ
    have hidx : idx < 2 * e + 5 := List.mem_range.mp hmem
    refine hwblk ⟨idx, hidx⟩ ys (fun u hu ↦ dite_eq_left hu) (fun t ↦ ?_)
    by_cases hE0 : E = 0
    · exfalso; have := t.isLt; omega
    · have hEp : 0 < E := Nat.pos_of_ne_zero hE0
      dsimp [ys]
      rw [dite_eq_right (by omega : ¬ (e + 2) + idx * E + t.val < e + 2), dite_eq_right hE0]
      have hoff : (e + 2) + idx * E + t.val - (e + 2) = t.val + E * idx := by
        calc (e + 2) + idx * E + t.val - (e + 2)
            = (e + 2) + (idx * E + t.val) - (e + 2) := by rw [Nat.add_assoc]
          _ = idx * E + t.val := Nat.add_sub_cancel_left _ _
          _ = t.val + E * idx := by ring
      have hq : ((e + 2) + idx * E + t.val - (e + 2)) / E = idx := by
        rw [hoff, Nat.add_mul_div_left _ _ hEp, Nat.div_eq_of_lt t.isLt, Nat.zero_add]
      have hrm : ((e + 2) + idx * E + t.val - (e + 2)) % E = t.val := by
        rw [hoff, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
      congr 1
      · ext; exact hq
      · ext; exact hrm

/-- **Pheidas–Denef Theorem**: for every prime `p`, the existential theory of `(ℕ, 0, 1, +, |_p)`
is undecidable. -/
theorem isExistentiallyUndecidable_nat_pDivisibility {p : ℕ} (hp : p.Prime) :
    @IsExistentiallyUndecidable Language.pDivisibility _ ℕ (pDivStructure p) := by
  let _S : Language.pDivisibility.Structure ℕ := pDivStructure p
  let zTerm : Language.pDivisibility.Term (Empty ⊕ Fin 1) := Term.func .zero Fin.elim0
  let oTerm : Language.pDivisibility.Term (Empty ⊕ Fin 1) := Term.func .one Fin.elim0
  let addTerm : Language.pDivisibility.Term (Empty ⊕ Fin 3) := Term.func .add ![&0, &1]
  exact @IsExistentiallyUndecidable.of_pDivisibility_coding Language.pDivisibility _ ℕ _ p hp
    id Function.injective_id
    ((&0).bdEqual (&0)) (BoundedFormula.IsAtomic.equal _ _).isExistential
      (fun m ↦ by simp [BoundedFormula.realize_bdEqual])
    ((&0).bdEqual zTerm) (BoundedFormula.IsAtomic.equal _ _).isExistential
      (fun m ↦ by rw [BoundedFormula.realize_bdEqual]; exact Iff.rfl)
    ((&0).bdEqual oTerm) (BoundedFormula.IsAtomic.equal _ _).isExistential
      (fun m ↦ by rw [BoundedFormula.realize_bdEqual]; exact Iff.rfl)
    (addTerm.bdEqual (&2)) (BoundedFormula.IsAtomic.equal _ _).isExistential
      (fun a b c ↦ by rw [BoundedFormula.realize_bdEqual]; exact Iff.rfl)
    (BoundedFormula.rel .pDvd ![&0, &1]) (BoundedFormula.IsAtomic.rel _ _).isExistential
      (fun a b _ _ ↦ by exact Iff.rfl)

/-- For every prime `p`, the complete first-order theory of `(ℕ, 0, 1, +, |_p)` is undecidable. -/
theorem isUndecidable_completeTheory_nat_pDivisibility {p : ℕ} (hp : p.Prime) :
    (@Language.completeTheory Language.pDivisibility ℕ (pDivStructure p)).IsUndecidable := by
  let _S : Language.pDivisibility.Structure ℕ := pDivStructure p
  exact (isExistentiallyUndecidable_nat_pDivisibility hp).isUndecidable_completeTheory

end ExistentialCoding

end Language

end FirstOrder
