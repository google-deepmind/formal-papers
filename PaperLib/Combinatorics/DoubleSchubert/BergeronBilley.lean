module

public import PaperLib.Combinatorics.DoubleSchubert.PipeDream
public import PaperLib.Combinatorics.DoubleSchubert.PipeDreamLadder
public import PaperLib.Combinatorics.DoubleSchubert.SingleSchubert

/-!
# NilCoxeter Operator Proof of the Bergeron–Billey Formula for Schubert Polynomials

Proves the Bergeron–Billey pipe-dream expansion formula for single Schubert polynomials
$\mathfrak{S}_w(x) = \sum_{D \in \mathrm{RP}(n, w)} \mathrm{wt}(D)$ via the Fomin–Stanley
nilCoxeter algebra action on $S_\infty$-indexed polynomial functions and its Yang–Baxter
commutation relation. Deduces coefficient combinatorics, integer coefficient nonnegativity,
Lehmer-code leading-term unitriangularity, the exact single-monomial characterization
($\mathfrak{S}_w(x)$ is a single monic monomial iff $w$ is dominant), and the explicit $4132$
witness.

## Main declarations

* NilCoxeter operators & Yang–Baxter relation: `deltaOne`, `nilAct`, `nilAct_nilAct`,
  `nilAct_comm`, `nilAct_braid`, `hOp`, `hOp_add`, `hOp_comm`, `hOp_yangBaxter`, `rowOp`,
  `rowOp_comm_hOp`, `hOp_sub_rowOp_pair`.
* Bergeron–Billey formula: `pipeDreamSum`, `fullRowOp`,
  `fullRowOp_deltaOne_eq_pipeDreamSum`, `adjNatDivDiff_pipeDreamSum`,
  `schubertPoly_eq_sum_reducedPipeDreams`.
* Consequences & witnesses: `coeff_schubertPoly_eq_card_reducedPipeDreams`,
  `coeff_schubertPoly_nonneg`, `coeff_schubertPoly_lehmerCode`,
  `lex_lehmerCode_le_of_coeff_schubertPoly_ne_zero`, `PipeDream.rowMoment`,
  `PipeDream.rowMoment_eq_sum_rowWeight`, `rowMoment_add_of_ladderStep`,
  `isSingleMonomial_schubertPoly_iff_isDominant`, `schubertPoly_int_perm4132`,
  `not_isSingleMonomial_schubertPoly_perm4132`.

## References

* Dora Woodruff, *Single-SEM Schubert Polynomials*, arXiv:2503.03903 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.DoubleSchubert

section NilCoxeterOperators

/-- The indicator function $\delta_1 : S_\infty \to A$ sending $1$ to $1$ and all other
elements to $0$. -/
noncomputable def deltaOne (A : Type*) [Zero A] [One A] (w : SymmInf) : A :=
  @ite _ (w = 1) (Classical.propDecidable _) 1 0

lemma deltaOne_def (A : Type*) [Zero A] [One A] (w : SymmInf) :
    deltaOne A w = @ite _ (w = 1) (Classical.propDecidable _) 1 0 := rfl

@[simp] theorem deltaOne_one (A : Type*) [Zero A] [One A] : deltaOne A 1 = 1 := by
  simp [deltaOne_def]

/-- Evaluation of `deltaOne` away from the identity. -/
theorem deltaOne_of_ne (A : Type*) [Zero A] [One A] {w : SymmInf} (hw : w ≠ 1) :
    deltaOne A w = 0 := by
  simp [deltaOne_def, hw]

/-- Evaluation of `deltaOne` using any decidability instance on `w = 1`. -/
theorem deltaOne_apply (A : Type*) [Zero A] [One A] (w : SymmInf) [Decidable (w = 1)] :
    deltaOne A w = if w = 1 then 1 else 0 := by
  split_ifs with h <;> simp [deltaOne_def, h]

/-- Right nilCoxeter generator action $u_i(F)(w) = F(w s_i)$ if $\ell(w s_i) < \ell(w)$ and $0$
otherwise. -/
noncomputable def nilAct {M : Type*} [Zero M] (i : ℕ) (F : SymmInf → M) (w : SymmInf) : M :=
  if coxeterLength (w * simpleReflection i) < coxeterLength w then
    F (w * simpleReflection i)
  else 0

lemma nilAct_def {M : Type*} [Zero M] (i : ℕ) (F : SymmInf → M) (w : SymmInf) :
    nilAct i F w =
      if coxeterLength (w * simpleReflection i) < coxeterLength w then
        F (w * simpleReflection i)
      else 0 := rfl

/-- Additivity of `nilAct i` in the function argument. -/
theorem nilAct_add {M : Type*} [AddZeroClass M] (i : ℕ) (F G : SymmInf → M) :
    nilAct i (F + G) = nilAct i F + nilAct i G := by
  ext w; simp only [nilAct_def, Pi.add_apply]; split_ifs <;> simp

/-- Equivariance of `nilAct i` under scalar multiplication. -/
theorem nilAct_smul {A M : Type*} [Zero M] [SMulZeroClass A M] (i : ℕ) (c : A)
    (F : SymmInf → M) : nilAct i (c • F) = c • nilAct i F := by
  ext w; simp only [nilAct_def, Pi.smul_apply]; split_ifs <;> simp

private lemma nilAct_sum {M ι : Type*} [AddCommMonoid M] (s : Finset ι) (i : ℕ)
    (f : ι → SymmInf → M) : nilAct i (∑ x ∈ s, f x) = ∑ x ∈ s, nilAct i (f x) := by
  ext w; simp only [nilAct_def, Finset.sum_apply]; split_ifs <;> simp

/-- Nilpotence relation $u_i^2 = 0$ for the nilCoxeter action. -/
@[simp] theorem nilAct_nilAct {M : Type*} [Zero M] (i : ℕ) (F : SymmInf → M) :
    nilAct i (nilAct i F) = 0 := by
  ext w; simp only [nilAct_def, Pi.zero_apply]
  split_ifs with h1 h2
  · rw [mul_assoc, simpleReflection_mul_self, mul_one] at h2; omega
  · rfl
  · rfl

/-- Far commutation $u_i u_j = u_j u_i$ whenever $|i - j| \ge 2$. -/
theorem nilAct_comm {M : Type*} [Zero M] {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i)
    (F : SymmInf → M) : nilAct i (nilAct j F) = nilAct j (nilAct i F) := by
  ext w
  simp only [nilAct_def, coxeterLength_mul_simpleReflection_lt_iff, Subgroup.coe_mul,
    Equiv.Perm.coe_mul, Function.comp_apply, coe_simpleReflection]
  have hfi : Equiv.swap i (i + 1) j = j := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hfi1 : Equiv.swap i (i + 1) (j + 1) = j + 1 :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hfj : Equiv.swap j (j + 1) i = i := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hfj1 : Equiv.swap j (j + 1) (i + 1) = i + 1 :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  rw [hfi, hfi1, hfj, hfj1, mul_assoc w, simpleReflection_comm h, ← mul_assoc w]
  split_ifs <;> rfl

/-- Braid relation $u_i u_{i+1} u_i = u_{i+1} u_i u_{i+1}$ for the nilCoxeter action. -/
theorem nilAct_braid {M : Type*} [Zero M] (i : ℕ) (F : SymmInf → M) :
    nilAct i (nilAct (i + 1) (nilAct i F)) =
      nilAct (i + 1) (nilAct i (nilAct (i + 1) F)) := by
  ext w
  simp only [nilAct_def, coxeterLength_mul_simpleReflection_lt_iff, Subgroup.coe_mul,
    Equiv.Perm.coe_mul, Function.comp_apply, coe_simpleReflection]
  have ha1 : Equiv.swap i (i + 1) i = i + 1 := Equiv.swap_apply_left _ _
  have ha2 : Equiv.swap i (i + 1) (i + 1) = i := Equiv.swap_apply_right _ _
  have ha3 : Equiv.swap i (i + 1) (i + 2) = i + 2 :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hb1 : Equiv.swap (i + 1) (i + 2) i = i :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hb2 : Equiv.swap (i + 1) (i + 2) (i + 1) = i + 2 := Equiv.swap_apply_left _ _
  have hb3 : Equiv.swap (i + 1) (i + 2) (i + 2) = i + 1 := Equiv.swap_apply_right _ _
  have hbraid :
      w * simpleReflection i * simpleReflection (i + 1) * simpleReflection i =
        w * simpleReflection (i + 1) * simpleReflection i * simpleReflection (i + 1) := by
    rw [mul_assoc w, mul_assoc w, simpleReflection_braid, ← mul_assoc w, ← mul_assoc w]
  simp only [show i + 1 + 1 = i + 2 from rfl, ha1, ha2, ha3, hb1, hb2, hb3]
  split_ifs
  · rw [hbraid]
  all_goals rfl

private lemma foldl_nilAct_apply {M : Type*} [Zero M] (L : List ℕ) (F : SymmInf → M)
    (w : SymmInf) :
    L.foldl (fun G k ↦ nilAct k G) F w =
      if coxeterLength w = coxeterLength (w * (wordProd L)⁻¹) + L.length then
        F (w * (wordProd L)⁻¹)
      else 0 := by
  induction L using List.reverseRecOn generalizing w with
  | nil => simp
  | append_singleton L a ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, nilAct_def, wordProd_append,
      wordProd_singleton, mul_inv_rev, simpleReflection_inv,
      ← mul_assoc w (simpleReflection a) (wordProd L)⁻¹, List.length_append,
      List.length_singleton]
    by_cases hdesc : coxeterLength (w * simpleReflection a) < coxeterLength w
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdesc h), ih (w * simpleReflection a)]
      have hadd := coxeterLength_mul_simpleReflection_add_one_of_gt
        (coxeterLength_mul_simpleReflection_lt_iff.mp hdesc)
      split_ifs <;> first | rfl | omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdesc)]
      split_ifs with heq
      · exfalso
        have h1 := coxeterLength_mul_le (w * simpleReflection a * (wordProd L)⁻¹) (wordProd L)
        have h2 := coxeterLength_wordProd_le L
        rw [mul_assoc, inv_mul_cancel, mul_one] at h1; omega
      · rfl

/-- Evaluating a word of nilCoxeter generators on `deltaOne` detects reduced expressions of
`w`. -/
theorem foldl_nilAct_deltaOne (A : Type*) [Zero A] [One A] (L : List ℕ) (w : SymmInf)
    [Decidable (w = wordProd L ∧ L.length = coxeterLength w)] :
    L.foldl (fun G k ↦ nilAct k G) (deltaOne A) w =
      if w = wordProd L ∧ L.length = coxeterLength w then 1 else 0 := by
  rw [foldl_nilAct_apply]
  split_ifs with hlen hcond hcond
  · rcases hcond with ⟨rfl, _⟩; rw [mul_inv_cancel, deltaOne_one]
  · exact deltaOne_of_ne A fun h1 ↦ hcond
      ⟨mul_inv_eq_one.mp h1, by rw [h1, coxeterLength_one, zero_add] at hlen; exact hlen.symm⟩
  · exfalso; rcases hcond with ⟨rfl, hlen'⟩
    rw [mul_inv_cancel, coxeterLength_one, zero_add] at hlen; exact hlen hlen'.symm
  · rfl

/-- The Fomin–Stanley exponential operator $h_i(t) = 1 + t \cdot u_i$ on $S_\infty \to A$. -/
noncomputable def hOp {A : Type*} [CommSemiring A] (i : ℕ) (t : A) (F : SymmInf → A) :
    SymmInf → A :=
  F + t • nilAct i F

lemma hOp_def {A : Type*} [CommSemiring A] (i : ℕ) (t : A) (F : SymmInf → A) :
    hOp i t F = F + t • nilAct i F := rfl

@[simp] theorem hOp_apply {A : Type*} [CommSemiring A] (i : ℕ) (t : A) (F : SymmInf → A)
    (w : SymmInf) : hOp i t F w = F w + t * nilAct i F w := rfl

/-- Additivity of `hOp` in the parameter: $h_i(t) \circ h_i(s) = h_i(s + t)$. -/
theorem hOp_add {A : Type*} [CommSemiring A] (i : ℕ) (s t : A) (F : SymmInf → A) :
    hOp i t (hOp i s F) = hOp i (s + t) F := by
  ext w
  simp only [hOp_apply, hOp_def, nilAct_add, nilAct_smul, nilAct_nilAct, smul_zero, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero]
  ring

/-- Distant commutation of `hOp` operators: $h_i(t) \circ h_j(s) = h_j(s) \circ h_i(t)$ for
$|i - j| \ge 2$. -/
theorem hOp_comm {A : Type*} [CommSemiring A] {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i)
    (s t : A) (F : SymmInf → A) : hOp i t (hOp j s F) = hOp j s (hOp i t F) := by
  ext w
  simp only [hOp_apply, hOp_def, nilAct_add, nilAct_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [nilAct_comm h]
  ring

/-- **Yang–Baxter relation** for Fomin–Stanley operators:
$h_{i+1}(x) h_i(x + y) h_{i+1}(y) = h_i(y) h_{i+1}(x + y) h_i(x)$. -/
theorem hOp_yangBaxter {A : Type*} [CommSemiring A] (i : ℕ) (x y : A) (F : SymmInf → A) :
    hOp (i + 1) x (hOp i (x + y) (hOp (i + 1) y F)) =
      hOp i y (hOp (i + 1) (x + y) (hOp i x F)) := by
  ext w
  simp only [hOp_apply, hOp_def, nilAct_add, nilAct_smul, nilAct_nilAct, smul_zero, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, add_zero]
  rw [nilAct_braid]
  ring

private lemma map_hOp {A B : Type*} [CommSemiring A] [CommSemiring B] (φ : A →+* B)
    (i : ℕ) (t : A) (F : SymmInf → A) (w : SymmInf) :
    φ (hOp i t F w) = hOp i (φ t) (fun v ↦ φ (F v)) w := by
  simp only [hOp_apply, map_add, map_mul, nilAct_def]
  split_ifs <;> simp

/-- The row operator $D_{r, b}(t) = h_r(t) h_{r+1}(t) \cdots h_b(t)$ applying $h_b(t)$ first
down to $h_r(t)$ last (equal to the identity when $b < r$). -/
noncomputable def rowOp {A : Type*} [CommSemiring A] (b r : ℕ) (t : A) (F : SymmInf → A) :
    SymmInf → A :=
  ((List.Ico r (b + 1)).reverse).foldl (fun G k ↦ hOp k t G) F

lemma rowOp_def {A : Type*} [CommSemiring A] (b r : ℕ) (t : A) (F : SymmInf → A) :
    rowOp b r t F = ((List.Ico r (b + 1)).reverse).foldl (fun G k ↦ hOp k t G) F := rfl

@[simp] theorem rowOp_of_lt {A : Type*} [CommSemiring A] {b r : ℕ} (h : b < r) (t : A)
    (F : SymmInf → A) : rowOp b r t F = F := by
  rw [rowOp_def, List.Ico.eq_empty_iff.mpr (by omega)]; rfl

/-- Left decomposition $D_{r, b}(t) = h_r(t) \circ D_{r+1, b}(t)$ whenever $r \le b$. -/
theorem rowOp_eq_hOp_comp {A : Type*} [CommSemiring A] {b r : ℕ} (h : r ≤ b) (t : A)
    (F : SymmInf → A) : rowOp b r t F = hOp r t (rowOp b (r + 1) t F) := by
  rw [rowOp_def, rowOp_def, List.Ico.eq_cons (by omega), List.reverse_cons, List.foldl_concat]

/-- Commutation of a row operator $D_{k, b}(s)$ with a lower generator $h_r(t)$ whenever
$r + 2 \le k$. -/
theorem rowOp_comm_hOp {A : Type*} [CommSemiring A] {b k r : ℕ} (h : r + 2 ≤ k) (s t : A)
    (F : SymmInf → A) : rowOp b k s (hOp r t F) = hOp r t (rowOp b k s F) := by
  rw [rowOp_def, rowOp_def]
  have hmem : ∀ j ∈ (List.Ico k (b + 1)).reverse, r + 2 ≤ j := fun j hj ↦ by
    have := (List.Ico.mem.mp (List.mem_reverse.mp hj)).1; omega
  generalize (List.Ico k (b + 1)).reverse = L at hmem ⊢
  induction L generalizing F with
  | nil => rfl
  | cons j L ih =>
    simp only [List.foldl_cons]
    rw [hOp_comm (Or.inr (hmem j (List.mem_cons_self ..))),
      ih _ (fun x hx ↦ hmem x (List.mem_cons_of_mem j hx))]

private lemma map_rowOp {A B : Type*} [CommSemiring A] [CommSemiring B] (φ : A →+* B)
    (b r : ℕ) (t : A) (F : SymmInf → A) (w : SymmInf) :
    φ (rowOp b r t F w) = rowOp b r (φ t) (fun v ↦ φ (F v)) w := by
  rw [rowOp_def, rowOp_def]
  generalize (List.Ico r (b + 1)).reverse = L
  induction L generalizing F with
  | nil => rfl
  | cons k L ih =>
    simp only [List.foldl_cons]
    rw [ih (hOp k t F), show (fun v ↦ φ (hOp k t F v)) = hOp k (φ t) (fun v ↦ φ (F v)) from
      funext fun v ↦ map_hOp φ k t F v]

/-- **Yang–Baxter row-swap identity**: for $r \le b$ and $x, y \in A$,
$h_r(x - y) \circ D_{r+1, b}(x) \circ D_{r, b}(y) = D_{r+1, b}(y) \circ D_{r, b}(x)$. -/
theorem hOp_sub_rowOp_pair {A : Type*} [CommRing A] {b r : ℕ} (h : r ≤ b) (x y : A)
    (F : SymmInf → A) :
    hOp r (x - y) (rowOp b (r + 1) x (rowOp b r y F)) =
      rowOp b (r + 1) y (rowOp b r x F) := by
  obtain ⟨d, hd⟩ : ∃ d, b = r + d := ⟨b - r, (Nat.add_sub_cancel' h).symm⟩
  subst hd
  induction d generalizing r F with
  | zero =>
    rw [Nat.add_zero, rowOp_eq_hOp_comp le_rfl, rowOp_eq_hOp_comp le_rfl]
    simp only [rowOp_of_lt (Nat.lt_succ_self r)]
    rw [hOp_add, add_sub_cancel]
  | succ d ih =>
    have h1 : r ≤ r + (d + 1) := by omega
    have h2 : r + 1 ≤ r + (d + 1) := by omega
    have ih' := @ih (r + 1) F (by omega)
    rw [show r + 1 + d = r + (d + 1) from by omega] at ih'
    have hyb := (hOp_yangBaxter r y (x - y)
      (rowOp (r + (d + 1)) (r + 2) x (rowOp (r + (d + 1)) (r + 1) y F))).symm
    rw [add_sub_cancel] at hyb
    rw [rowOp_eq_hOp_comp h1, rowOp_eq_hOp_comp h2,
      rowOp_comm_hOp (by omega : r + 2 ≤ r + 2), hyb, ih',
      ← rowOp_comm_hOp (by omega : r + 2 ≤ r + 2), ← rowOp_eq_hOp_comp h1,
      ← rowOp_eq_hOp_comp h2]

end NilCoxeterOperators

section PipeDreamSumAndBergeronBilley

/-- The reduced pipe-dream weight sum $\sum_{D \in \mathrm{RP}(n, w)} \mathrm{wt}(D) \in R[x]$. -/
noncomputable def pipeDreamSum (n : ℕ) (R : Type*) [CommSemiring R] (w : SymmInf) :
    MvPolynomial ℕ R :=
  ∑ D ∈ reducedPipeDreams n w, D.weight R

lemma pipeDreamSum_def (n : ℕ) (R : Type*) [CommSemiring R] (w : SymmInf) :
    pipeDreamSum n R w = ∑ D ∈ reducedPipeDreams n w, D.weight R := rfl

/-- The full Fomin–Stanley row-operator composition over rows $0, \dots, n - 2$ for size-$n$
pipe dreams. -/
noncomputable def fullRowOp (n : ℕ) (R : Type*) [CommSemiring R]
    (F : SymmInf → MvPolynomial ℕ R) : SymmInf → MvPolynomial ℕ R :=
  (List.range (n - 1)).foldl (fun G r ↦ rowOp (n - 2) r (MvPolynomial.X r) G) F

lemma fullRowOp_def (n : ℕ) (R : Type*) [CommSemiring R] (F : SymmInf → MvPolynomial ℕ R) :
    fullRowOp n R F =
      (List.range (n - 1)).foldl (fun G r ↦ rowOp (n - 2) r (MvPolynomial.X r) G) F := rfl

private def rowBoxes (n r : ℕ) : List (Fin n × Fin n) :=
  ((List.range (n - 1 - r)).reverse).filterMap fun c ↦
    if h : r < n ∧ c < n then some (⟨r, h.1⟩, ⟨c, h.2⟩) else none

private def upperBoxesList (n : ℕ) : List (Fin n × Fin n) :=
  (List.range (n - 1)).flatMap (rowBoxes n)

private def subword {n : ℕ} (L : List (Fin n × Fin n)) (S : Finset (Fin n × Fin n)) :
    List ℕ :=
  L.filterMap fun p ↦ if p ∈ S then some (p.1.val + p.2.val) else none

private noncomputable def pipeDreamFold {n : ℕ} {R : Type*} [CommSemiring R]
    (L : List (Fin n × Fin n)) (F : SymmInf → MvPolynomial ℕ R) :
    SymmInf → MvPolynomial ℕ R :=
  L.foldl (fun G p ↦ hOp (p.1.val + p.2.val) (MvPolynomial.X p.1.val) G) F

private lemma mem_rowBoxes_iff {n r : ℕ} {p : Fin n × Fin n} :
    p ∈ rowBoxes n r ↔ p.1.val = r ∧ p.1.val + p.2.val + 1 < n := by
  simp only [rowBoxes, List.mem_filterMap, List.mem_reverse, List.mem_range]
  refine ⟨fun ⟨c, hc, hval⟩ ↦ ?_, fun ⟨hr, hrc⟩ ↦ ⟨p.2.val, by omega, ?_⟩⟩
  · by_cases h : r < n ∧ c < n
    · rw [dite_eq_left h, Option.some.injEq] at hval; subst hval; dsimp; exact ⟨rfl, by omega⟩
    · simp [h] at hval
  · simp [hr ▸ p.1.isLt, p.2.isLt, Prod.ext_iff, Fin.ext_iff, hr]

private lemma nodup_filterMap {α β : Type*} {f : α → Option β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ a b y, f a = some y → f b = some y → a = b) :
    (L.filterMap f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    cases ha : f a with
    | none => simp [ha, ih hnd.2]
    | some y =>
      simp only [List.filterMap_cons, ha, List.nodup_cons, List.mem_filterMap]
      exact ⟨fun ⟨b, hb, hfb⟩ ↦ hnd.1 ((hinj a b y ha hfb) ▸ hb), ih hnd.2⟩

private lemma nodup_rowBoxes (n r : ℕ) : (rowBoxes n r).Nodup := by
  refine nodup_filterMap (List.nodup_reverse.mpr List.nodup_range) fun a b y ha hb ↦ ?_
  by_cases h1 : r < n ∧ a < n <;> by_cases h2 : r < n ∧ b < n
  · rw [dite_eq_left h1, Option.some.injEq] at ha
    rw [dite_eq_left h2, Option.some.injEq] at hb
    exact congrArg (fun p : Fin n × Fin n ↦ p.2.val) (ha.trans hb.symm)
  · simp [h2] at hb
  · simp [h1] at ha
  · simp [h1] at ha

private lemma nodup_upperBoxesList (n : ℕ) : (upperBoxesList n).Nodup := by
  rw [upperBoxesList, List.nodup_flatMap]
  refine ⟨fun r _ ↦ nodup_rowBoxes n r, List.pairwise_iff_get.mpr fun i j hij p hp1 hp2 ↦ ?_⟩
  exact ((List.nodup_range).get_inj_iff.ne.mpr hij.ne)
    ((mem_rowBoxes_iff.mp hp1).1.symm.trans (mem_rowBoxes_iff.mp hp2).1)

private lemma toFinset_upperBoxesList (n : ℕ) :
    (upperBoxesList n).toFinset = (PipeDream.full n).crossings := by
  ext p
  simp only [List.mem_toFinset, upperBoxesList, List.mem_flatMap, List.mem_range,
    mem_rowBoxes_iff, PipeDream.mem_crossings_full]
  exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨p.1.val, by omega, rfl, h⟩⟩

private lemma subword_rowBoxes {n : ℕ} (D : PipeDream n) (r : ℕ) :
    subword (rowBoxes n r) D.crossings = D.rowWord r := by
  rw [subword, rowBoxes, D.rowWord_def]
  induction (List.range (n - 1 - r)).reverse with
  | nil => rfl
  | cons c L ih =>
    rw [List.filterMap_cons, List.filterMap_cons]
    by_cases h : r < n ∧ c < n
    · rw [dite_eq_left h, dite_eq_left h, List.filterMap_cons]
      split_ifs <;> simp [ih]
    · simp [h, ih]

private lemma subword_upperBoxesList {n : ℕ} (D : PipeDream n) :
    subword (upperBoxesList n) D.crossings = D.readingWord := by
  have hfm : ∀ (L : List ℕ) (f : ℕ → List (Fin n × Fin n)),
      subword (L.flatMap f) D.crossings = L.flatMap (fun x ↦ subword (f x) D.crossings) :=
    fun L f ↦ by
      induction L with
      | nil => rfl
      | cons a L ih =>
        simp only [List.flatMap_cons, subword, List.filterMap_append] at ih ⊢; rw [ih]
  rw [upperBoxesList, hfm, PipeDream.readingWord_def]
  simp_rw [subword_rowBoxes]
  rcases n with _ | m
  · rfl
  · rw [Nat.add_sub_cancel, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, PipeDream.rowWord_def,
      show m + 1 - 1 - m = 0 from by omega, List.range_zero, List.reverse_nil,
      List.filterMap_nil, List.append_nil]

private lemma pipeDreamFold_eq_sum {n : ℕ} {R : Type*} [CommSemiring R]
    (L : List (Fin n × Fin n)) (hnd : L.Nodup) (F : SymmInf → MvPolynomial ℕ R) :
    pipeDreamFold L F =
      ∑ S ∈ L.toFinset.powerset,
        (∏ p ∈ S, (MvPolynomial.X p.1.val : MvPolynomial ℕ R)) •
          ((subword L S).foldl (fun G k ↦ nilAct k G) F) := by
  induction L using List.reverseRecOn with
  | nil => simp [pipeDreamFold, subword]
  | append_singleton L q ih =>
    rw [List.nodup_append] at hnd
    have hq_not_L : q ∉ L := fun hq ↦ hnd.2.2 q hq q (List.mem_singleton_self q) rfl
    have hq_not_fin : q ∉ L.toFinset := List.mem_toFinset.not.mpr hq_not_L
    have hdisj : Disjoint L.toFinset.powerset (L.toFinset.powerset.image (insert q)) :=
      Finset.disjoint_left.mpr fun T hT1 hT2 ↦ by
        obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
        exact hq_not_fin (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self q U))
    have hinj : Set.InjOn (insert q) (L.toFinset.powerset : Set (Finset (Fin n × Fin n))) :=
      fun S₁ hS₁ S₂ hS₂ heq ↦ by
        have h1 : q ∉ S₁ := fun h ↦ hq_not_fin (Finset.mem_powerset.mp hS₁ h)
        have h2 : q ∉ S₂ := fun h ↦ hq_not_fin (Finset.mem_powerset.mp hS₂ h)
        rw [← Finset.erase_insert h1, heq, Finset.erase_insert h2]
    rw [pipeDreamFold, List.foldl_append, List.foldl_cons, List.foldl_nil, ← pipeDreamFold,
      ih hnd.1, List.toFinset_append, show [q].toFinset = {q} from rfl, Finset.union_singleton,
      Finset.powerset_insert L.toFinset q, Finset.sum_union hdisj, hOp_def,
      Finset.sum_image hinj, nilAct_sum]
    have hsmul : ∀ (s : Finset (Finset (Fin n × Fin n)))
        (g : Finset (Fin n × Fin n) → SymmInf → MvPolynomial ℕ R) (c : MvPolynomial ℕ R),
        c • (∑ x ∈ s, g x) = ∑ x ∈ s, c • g x := fun s g c ↦ by ext w; simp [Finset.mul_sum]
    rw [hsmul]
    congr 1
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hqS : q ∉ S := fun hq ↦ hq_not_fin (Finset.mem_powerset.mp hS hq)
      simp [subword, hqS]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hqS : q ∉ S := fun hq ↦ hq_not_fin (Finset.mem_powerset.mp hS hq)
      have hsw : subword (L ++ [q]) (insert q S) = subword L S ++ [q.1.val + q.2.val] := by
        rw [subword, List.filterMap_append, List.filterMap_cons,
          ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_insert_self q S) h),
          List.filterMap_nil, subword]
        congr 1; exact List.filterMap_congr rfl fun p hp ↦ by
          have hpq : p ≠ q := fun h ↦ hq_not_L (h ▸ hp)
          simp [hpq]
      rw [nilAct_smul, smul_smul, Finset.prod_insert hqS, hsw, List.foldl_append,
        List.foldl_cons, List.foldl_nil]

private lemma pipeDreamFold_rowBoxes {n r : ℕ} {R : Type*} [CommSemiring R] (hr : r < n - 1)
    (F : SymmInf → MvPolynomial ℕ R) :
    pipeDreamFold (rowBoxes n r) F = rowOp (n - 2) r (MvPolynomial.X r) F := by
  rw [pipeDreamFold, rowBoxes, rowOp_def]
  have hIco : (List.Ico r (n - 2 + 1)).reverse =
      ((List.range (n - 1 - r)).reverse).map (r + ·) := by
    rw [List.map_reverse, show n - 2 + 1 = r + (n - 1 - r) by omega]
    congr 1; clear hr F; generalize n - 1 - r = m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, ← ih, Nat.add_succ,
        List.Ico.succ_top (Nat.le_add_right r m)]
  rw [hIco]
  have hfold : ∀ cList : List ℕ, (∀ c ∈ cList, c < n - 1 - r) →
      ∀ (G : SymmInf → MvPolynomial ℕ R),
      (cList.filterMap fun c ↦
        if h : r < n ∧ c < n then
          some ((⟨r, h.1⟩, ⟨c, h.2⟩) : Fin n × Fin n)
        else none).foldl
        (fun H p ↦ hOp (p.1.val + p.2.val) (MvPolynomial.X p.1.val) H) G =
      (cList.map (r + ·)).foldl (fun H k ↦ hOp k (MvPolynomial.X r) H) G := fun cList ↦ by
    induction cList with
    | nil => intro _ _; rfl
    | cons c cList ih =>
      intro hc G
      have hc0 : r < n ∧ c < n := by have := hc c (List.mem_cons_self ..); omega
      rw [List.filterMap_cons, dite_eq_left hc0, List.map_cons, List.foldl_cons, List.foldl_cons]
      exact ih (fun x hx ↦ hc x (List.mem_cons_of_mem c hx)) _
  exact hfold _ (fun c hc ↦ List.mem_range.mp (List.mem_reverse.mp hc)) F

private lemma pipeDreamFold_upperBoxesList {n : ℕ} {R : Type*} [CommSemiring R]
    (F : SymmInf → MvPolynomial ℕ R) :
    pipeDreamFold (upperBoxesList n) F = fullRowOp n R F := by
  have hfm : ∀ (L : List ℕ) (f : ℕ → List (Fin n × Fin n)) (G : SymmInf → MvPolynomial ℕ R),
      pipeDreamFold (L.flatMap f) G = L.foldl (fun H a ↦ pipeDreamFold (f a) H) G := fun L f ↦ by
    induction L with
    | nil => intro _; rfl
    | cons a L ih =>
      intro G; simp only [List.flatMap_cons, pipeDreamFold, List.foldl_append]; exact ih _
  rw [upperBoxesList, hfm, fullRowOp_def]
  have hmem : ∀ r ∈ List.range (n - 1), r < n - 1 := fun _ hr ↦ List.mem_range.mp hr
  generalize List.range (n - 1) = L at hmem ⊢
  induction L generalizing F with
  | nil => rfl
  | cons r L ih =>
    simp only [List.foldl_cons, pipeDreamFold_rowBoxes (hmem r (List.mem_cons_self ..))]
    exact ih _ (fun x hx ↦ hmem x (List.mem_cons_of_mem r hx))

/-- Expansion of the full Fomin–Stanley operator on $\delta_1$ into the reduced pipe-dream sum. -/
theorem fullRowOp_deltaOne_eq_pipeDreamSum (n : ℕ) (R : Type*) [CommSemiring R] (w : SymmInf) :
    fullRowOp n R (deltaOne (MvPolynomial ℕ R)) w = pipeDreamSum n R w := by
  classical
  rw [← pipeDreamFold_upperBoxesList,
    pipeDreamFold_eq_sum _ (nodup_upperBoxesList n), Finset.sum_apply, toFinset_upperBoxesList]
  have hbij :
      ∑ S ∈ (PipeDream.full n).crossings.powerset,
        ((∏ p ∈ S, (MvPolynomial.X p.1.val : MvPolynomial ℕ R)) •
          ((subword (upperBoxesList n) S).foldl (fun G k ↦ nilAct k G)
            (deltaOne (MvPolynomial ℕ R)))) w =
      ∑ D : PipeDream n,
        if D ∈ reducedPipeDreams n w then D.weight R else 0 := by
    refine Finset.sum_bij (fun S hS ↦ ⟨S, fun p hp ↦
        (PipeDream.mem_crossings_full.mp (Finset.mem_powerset.mp hS hp))⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg PipeDream.crossings h)
      (fun D _ ↦ ⟨D.crossings, Finset.mem_powerset.mpr fun p hp ↦
        PipeDream.mem_crossings_full.mpr (D.mem_upper p hp), PipeDream.ext rfl⟩)
      fun S hS ↦ ?_
    let D : PipeDream n := ⟨S, fun p hp ↦
      PipeDream.mem_crossings_full.mp (Finset.mem_powerset.mp hS hp)⟩
    have hsw : subword (upperBoxesList n) S = D.readingWord := subword_upperBoxesList D
    have hwD : ∏ p ∈ S, (MvPolynomial.X p.1.val : MvPolynomial ℕ R) = D.weight R :=
      (D.weight_eq_prod_X R).symm
    simp only [Pi.smul_apply, smul_eq_mul, hsw, foldl_nilAct_deltaOne, hwD,
      ← D.wirePerm_eq_wordProd_readingWord]
    change D.weight R * (if w = D.wirePerm ∧ D.readingWord.length = coxeterLength w then 1 else 0) =
      if D ∈ reducedPipeDreams n w then D.weight R else 0
    by_cases hw : w = D.wirePerm
    · subst hw
      by_cases hred : D.IsReduced
      · simp [mem_reducedPipeDreams_iff, hred, D.isReduced_iff_length_readingWord.mp hred]
      · simp [mem_reducedPipeDreams_iff, hred, mt D.isReduced_iff_length_readingWord.mpr hred]
    · have hm : D ∉ reducedPipeDreams n w := fun hm ↦
        hw (mem_reducedPipeDreams_iff.mp hm).2.symm
      simp [hw, hm]
  rw [hbij, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, pipeDreamSum_def]

private lemma foldl_congr_op {α β : Type*} (L : List β) {f g : α → β → α}
    (h : ∀ x ∈ L, ∀ a, f a x = g a x) (a : α) : L.foldl f a = L.foldl g a := by
  induction L generalizing a with
  | nil => rfl
  | cons x L ih =>
    rw [List.foldl_cons, List.foldl_cons, h x (List.mem_cons_self ..)]
    exact ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy)) _

private lemma foldl_rowOp_comm_hOp {A : Type*} [CommSemiring A] (b r : ℕ) (s : A)
    (L : List ℕ) (hL : ∀ k ∈ L, r + 2 ≤ k) (t : ℕ → A) (F : SymmInf → A) :
    hOp r s (L.foldl (fun G k ↦ rowOp b k (t k) G) F) =
      L.foldl (fun G k ↦ rowOp b k (t k) G) (hOp r s F) := by
  induction L generalizing F with
  | nil => rfl
  | cons k L ih =>
    simp only [List.foldl_cons]
    rw [ih (fun m hm ↦ hL m (List.mem_cons_of_mem k hm)),
      rowOp_comm_hOp (hL k (List.mem_cons_self ..))]

private lemma fullRowOp_hOp_sub {n r : ℕ} {R : Type*} [CommRing R] (hr : r + 1 < n) :
    hOp r (MvPolynomial.X r - MvPolynomial.X (r + 1))
        (fun w ↦ MvPolynomial.rename (Equiv.swap r (r + 1))
          (fullRowOp n R (deltaOne (MvPolynomial ℕ R)) w)) =
      fullRowOp n R (deltaOne (MvPolynomial ℕ R)) := by
  let φ : MvPolynomial ℕ R →+* MvPolynomial ℕ R :=
    (MvPolynomial.rename (Equiv.swap r (r + 1))).toRingHom
  have hmap_delta : (fun w ↦ φ (deltaOne (MvPolynomial ℕ R) w)) =
      deltaOne (MvPolynomial ℕ R) := by
    ext w; rw [deltaOne_def]; split_ifs <;> simp
  have hfold : ∀ (L : List ℕ) (F : SymmInf → MvPolynomial ℕ R),
      (fun w ↦ φ (L.foldl (fun G k ↦ rowOp (n - 2) k (MvPolynomial.X k) G) F w)) =
        L.foldl (fun G k ↦ rowOp (n - 2) k (φ (MvPolynomial.X k)) G) (fun w ↦ φ (F w)) := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons k L ih =>
      intro F; simp only [List.foldl_cons, ih]
      rw [show (fun w ↦ φ (rowOp (n - 2) k (MvPolynomial.X k) F w)) =
        rowOp (n - 2) k (φ (MvPolynomial.X k)) (fun w ↦ φ (F w)) from
        funext fun w ↦ map_rowOp φ (n - 2) k (MvPolynomial.X k) F w]
  change hOp r (MvPolynomial.X r - MvPolynomial.X (r + 1))
      (fun w ↦ φ (fullRowOp n R (deltaOne (MvPolynomial ℕ R)) w)) = _
  rw [fullRowOp_def, hfold, hmap_delta]
  let G₀ : SymmInf → MvPolynomial ℕ R :=
    (List.range r).foldl (fun G k ↦ rowOp (n - 2) k (MvPolynomial.X k) G)
      (deltaOne (MvPolynomial ℕ R))
  have hprefix : (List.range r).foldl (fun G k ↦ rowOp (n - 2) k (φ (MvPolynomial.X k)) G)
      (deltaOne (MvPolynomial ℕ R)) = G₀ := by
    refine foldl_congr_op (List.range r) (fun k hk G ↦ ?_) _
    have hkr : k < r := List.mem_range.mp hk
    simp [φ, Equiv.swap_apply_of_ne_of_ne (by omega : k ≠ r) (by omega : k ≠ r + 1)]
  have hφr : φ (MvPolynomial.X r) = MvPolynomial.X (r + 1) := by
    simp [φ, Equiv.swap_apply_left]
  have hφr1 : φ (MvPolynomial.X (r + 1)) = MvPolynomial.X r := by
    simp [φ, Equiv.swap_apply_right]
  rcases eq_or_lt_of_le (show r + 1 ≤ n - 1 by omega) with hlast | hmid
  · have hr_range : List.range (n - 1) = List.range r ++ [r] := by
      rw [← hlast, List.range_succ]
    rw [hr_range, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_cons, List.foldl_nil, hprefix, hφr]
    have hlt : n - 2 < r + 1 := by omega
    conv_lhs =>
      arg 3; rw [← rowOp_of_lt hlt (MvPolynomial.X r) (rowOp (n - 2) r (MvPolynomial.X (r + 1)) G₀)]
    rw [hOp_sub_rowOp_pair (by omega : r ≤ n - 2), rowOp_of_lt hlt]
  · have hr_range : List.range (n - 1) =
        List.range r ++ [r, r + 1] ++ List.Ico (r + 2) (n - 1) := by
      rw [← List.Ico.zero_bot (n - 1), ← List.Ico.zero_bot r,
        ← List.Ico.append_consecutive (Nat.zero_le r) (by omega : r ≤ n - 1),
        List.Ico.eq_cons (by omega : r < n - 1), List.Ico.eq_cons hmid, List.append_assoc]; rfl
    have htail : ∀ (L : List ℕ) (H : SymmInf → MvPolynomial ℕ R),
        (∀ k ∈ L, r + 2 ≤ k) →
        L.foldl (fun G k ↦ rowOp (n - 2) k (φ (MvPolynomial.X k)) G) H =
          L.foldl (fun G k ↦ rowOp (n - 2) k (MvPolynomial.X k) G) H := fun L H hL ↦ by
      refine foldl_congr_op L (fun k hk G ↦ ?_) H
      have hkr : r + 2 ≤ k := hL k hk
      simp [φ, Equiv.swap_apply_of_ne_of_ne (by omega : k ≠ r) (by omega : k ≠ r + 1)]
    rw [hr_range, List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_append,
      List.foldl_cons, List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_cons,
      List.foldl_nil, hprefix, hφr, hφr1]
    rw [htail _ _ (fun k hk ↦ (List.Ico.mem.mp hk).1),
      foldl_rowOp_comm_hOp (n - 2) r _ (List.Ico (r + 2) (n - 1))
        (fun k hk ↦ (List.Ico.mem.mp hk).1),
      hOp_sub_rowOp_pair (by omega : r ≤ n - 2)]

/-- Divided-difference action on the reduced pipe-dream weight sum for all $r + 1 < n$. -/
theorem adjNatDivDiff_pipeDreamSum {R : Type*} [CommRing R] {n r : ℕ} (hr : r + 1 < n)
    (w : SymmInf) :
    adjNatDivDiff R r (pipeDreamSum n R w) =
      if coxeterLength (w * simpleReflection r) < coxeterLength w then
        pipeDreamSum n R (w * simpleReflection r)
      else 0 := by
  let P : SymmInf → MvPolynomial ℕ R := pipeDreamSum n R
  let Q : SymmInf → MvPolynomial ℕ R :=
    fun v ↦ MvPolynomial.rename (Equiv.swap r (r + 1)) (P v)
  have hrel : ∀ u : SymmInf,
      (MvPolynomial.X r - MvPolynomial.X (r + 1)) * nilAct r Q u = P u - Q u := fun u ↦ by
    have h := congrFun (fullRowOp_hOp_sub (R := R) hr) u
    simp only [fullRowOp_deltaOne_eq_pipeDreamSum] at h
    have h' : hOp r (MvPolynomial.X r - MvPolynomial.X (r + 1)) Q u = P u := h
    rw [hOp_apply] at h'
    exact eq_sub_of_add_eq' h'
  change adjNatDivDiff R r (P w) = nilAct r P w
  rw [adjNatDivDiff_eq_iff, ← hrel w]
  congr 1
  simp only [nilAct_def]
  split_ifs with hdesc
  · have hdesc' : ¬ coxeterLength (w * simpleReflection r * simpleReflection r) <
        coxeterLength (w * simpleReflection r) := by
      rw [mul_assoc, simpleReflection_mul_self, mul_one]; omega
    have hfixed := hrel (w * simpleReflection r)
    rw [nilAct_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hdesc'), mul_zero] at hfixed
    exact sub_eq_zero.mp hfixed.symm
  · rfl

private lemma divDiff_pipeDreamSum_longestPerm {R : Type*} [CommRing R] (m : ℕ) :
    ∀ (L : List ℕ) (w : SymmInf), w ∈ symmSubgroup (m + 1) →
      wordProd L = w⁻¹ * longestPerm m → L.length = coxeterLength (w⁻¹ * longestPerm m) →
      (∀ r ∈ L, r + 1 < m + 1) →
      divDiff R (w⁻¹ * longestPerm m) (pipeDreamSum (m + 1) R (longestPerm m)) =
        pipeDreamSum (m + 1) R w := by
  intro L; induction L with
  | nil =>
    intro w _ hprod _ _
    rw [wordProd_nil, eq_comm, inv_mul_eq_one] at hprod
    subst hprod; simp
  | cons r L ih =>
    intro w hw hprod hlen hbd
    have hr : r + 1 < m + 1 := hbd r (List.mem_cons_self ..)
    have hbd' : ∀ j ∈ L, j + 1 < m + 1 := fun j hj ↦ hbd j (List.mem_cons_of_mem r hj)
    set v : SymmInf := w * simpleReflection r
    have hv : v ∈ symmSubgroup (m + 1) :=
      mul_mem hw ((simpleReflection_mem_symmSubgroup_iff r (m + 1)).mpr hr)
    have hvprod : wordProd L = v⁻¹ * longestPerm m := by
      dsimp only [v]; rw [mul_inv_rev, simpleReflection_inv, mul_assoc, ← hprod, wordProd_cons,
        ← mul_assoc, simpleReflection_mul_self, one_mul]
    have h1 := coxeterLength_inv_mul_longestPerm_add hw
    have h2 := coxeterLength_inv_mul_longestPerm_add hv
    have hvlen : L.length = coxeterLength (v⁻¹ * longestPerm m) := by
      have h3 := coxeterLength_mul_le w (simpleReflection r)
      have h4 := coxeterLength_wordProd_le L
      rw [coxeterLength_simpleReflection, show w * simpleReflection r = v from rfl] at h3
      rw [List.length_cons] at hlen
      rw [← hvprod] at h2 ⊢; omega
    have hv_desc : coxeterLength (v * simpleReflection r) < coxeterLength v := by
      rw [show v * simpleReflection r = w by simp [v, mul_assoc]]
      rw [List.length_cons, hvlen] at hlen; omega
    rw [divDiff_eq_prod_of_reduced hprod hlen, List.map_cons, List.prod_cons, mul_apply_eq_comp,
      ← divDiff_eq_prod_of_reduced hvprod hvlen, ih v hv hvprod hvlen hbd',
      adjNatDivDiff_pipeDreamSum hr, ite_eq_left_iff.mpr (fun h ↦ absurd hv_desc h)]
    simp [v, mul_assoc]

/-- **Bergeron–Billey formula**: for every $n \in \mathbb{N}_0$, every $w \in S_n$, and every
commutative ring $R$, the single Schubert polynomial equals the weight sum over all reduced pipe
dreams of size $n$ representing $w$:
$\mathfrak{S}_w(x) = \sum_{D \in \mathrm{RP}(n, w)} \mathrm{wt}(D)$. -/
theorem schubertPoly_eq_sum_reducedPipeDreams {R : Type*} [CommRing R] {n : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup n) :
    schubertPoly R w = ∑ D ∈ reducedPipeDreams n w, D.weight R := by
  rcases n with _ | m
  · obtain rfl : w = 1 := by ext i; exact hw i (Nat.zero_le i)
    rw [schubertPoly_one,
      show reducedPipeDreams 0 1 = {PipeDream.empty 0} from by
        ext D; rw [mem_reducedPipeDreams_iff, Finset.mem_singleton]
        exact ⟨fun _ ↦ PipeDream.ext (by ext ⟨i, _⟩; exact Fin.elim0 i),
          fun h ↦ h ▸ ⟨PipeDream.isReduced_empty 0, PipeDream.wirePerm_empty 0⟩⟩,
      Finset.sum_singleton, PipeDream.weight_empty]
  · have hbase : pipeDreamSum (m + 1) R (longestPerm m) = schubertPoly R (longestPerm m) := by
      rw [pipeDreamSum_def, reducedPipeDreams_of_isDominant (longestPerm_mem_symmSubgroup m)
        (isDominant_longestPerm m), Finset.sum_singleton, PipeDream.weight_def,
        rowWeight_bottomPipeDream, schubertPoly_longestPerm]
    obtain ⟨L, hprod, hlen, hbd⟩ := exists_reduced_word_of_mem_symmSubgroup
      (mul_mem (inv_mem hw) (longestPerm_mem_symmSubgroup m))
    rw [schubertPoly_eq_divDiff_longestPerm hw, ← hbase,
      divDiff_pipeDreamSum_longestPerm m L w hw hprod hlen hbd, pipeDreamSum_def]

end PipeDreamSumAndBergeronBilley

section ConsequencesAndWitnesses

/-- Coefficient formula: for $w \in S_n$, the coefficient of $x^m$ in $\mathfrak{S}_w(x)$ counts
the reduced pipe dreams in $\mathrm{RP}(n, w)$ with row weight $m$. -/
theorem coeff_schubertPoly_eq_card_reducedPipeDreams {R : Type*} [CommRing R] {n : ℕ} {w : SymmInf}
    (hw : w ∈ symmSubgroup n) (m : ℕ →₀ ℕ) :
    (schubertPoly R w).coeff m =
      (((reducedPipeDreams n w).filter fun D ↦ D.rowWeight = m).card : R) := by
  rw [schubertPoly_eq_sum_reducedPipeDreams hw, MvPolynomial.coeff_sum]
  simp_rw [PipeDream.weight_def, MvPolynomial.coeff_monomial, Finset.sum_boole]
  congr 2
  exact Finset.filter_congr fun _ _ ↦ eq_comm

/-- Positivity: every monomial coefficient of $\mathfrak{S}_w(x) \in \mathbb{Z}[x]$ is nonnegative.
-/
theorem coeff_schubertPoly_nonneg (w : SymmInf) (m : ℕ →₀ ℕ) :
    0 ≤ (schubertPoly ℤ w).coeff m := by
  obtain ⟨n, hw⟩ := exists_mem_symmSubgroup w
  rw [coeff_schubertPoly_eq_card_reducedPipeDreams hw m]
  exact Int.natCast_nonneg _

/-- Leading coefficient: the monomial $x^{\mathfrak{c}(w)}$ occurs in $\mathfrak{S}_w(x)$ with
coefficient $1$. -/
theorem coeff_schubertPoly_lehmerCode {R : Type*} [CommRing R] (w : SymmInf) :
    (schubertPoly R w).coeff (lehmerCode w) = 1 := by
  obtain ⟨n, hw⟩ := exists_mem_symmSubgroup w
  rw [coeff_schubertPoly_eq_card_reducedPipeDreams hw,
    show (reducedPipeDreams n w).filter (fun D ↦ D.rowWeight = lehmerCode w) =
      {bottomPipeDream hw} by
      ext D; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hD, hwt⟩ ↦ (rowWeight_eq_lehmerCode_iff_eq_bottomPipeDream hw hD).mp hwt,
        fun h ↦ h ▸ ⟨bottomPipeDream_mem_reducedPipeDreams hw, rowWeight_bottomPipeDream hw⟩⟩,
    Finset.card_singleton, Nat.cast_one]

/-- Lexicographic minimality: every nonzero monomial $x^m$ in $\mathfrak{S}_w(x)$ satisfies
$\mathfrak{c}(w) \le_{\mathrm{lex}} m$. -/
theorem lex_lehmerCode_le_of_coeff_schubertPoly_ne_zero {R : Type*} [CommRing R]
    {w : SymmInf} {m : ℕ →₀ ℕ} (hm : (schubertPoly R w).coeff m ≠ 0) :
    toLex (lehmerCode w) ≤ toLex m := by
  obtain ⟨n, hw⟩ := exists_mem_symmSubgroup w
  rw [coeff_schubertPoly_eq_card_reducedPipeDreams hw m] at hm
  have hne : ((reducedPipeDreams n w).filter fun D ↦ D.rowWeight = m).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]; intro he; simp [he] at hm
  obtain ⟨D, hD⟩ := hne
  rcases Finset.mem_filter.mp hD with ⟨hDrp, rfl⟩
  exact lex_lehmerCode_le_rowWeight_of_mem_reducedPipeDreams hw hDrp

/-- The row-index moment $\sum_{(r, c) \in D} r$ of a pipe dream $D$. -/
def PipeDream.rowMoment {n : ℕ} (D : PipeDream n) : ℕ := ∑ p ∈ D.crossings, p.1.val

lemma PipeDream.rowMoment_def {n : ℕ} (D : PipeDream n) :
    D.rowMoment = ∑ p ∈ D.crossings, p.1.val := rfl

/-- The row moment of a pipe dream depends only on its row-weight vector. -/
theorem PipeDream.rowMoment_eq_sum_rowWeight {n : ℕ} (D : PipeDream n) :
    D.rowMoment = ∑ r ∈ Finset.range n, r * D.rowWeight r := by
  rw [PipeDream.rowMoment_def]
  simp_rw [PipeDream.rowWeight_apply, Finset.card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [Finset.mem_range.mpr p.1.isLt]

/-- A ladder step of order $k$ strictly decreases the row moment by $k + 1$. -/
theorem rowMoment_add_of_ladderStep {n k : ℕ} {D₁ D₂ : PipeDream n} (h : LadderStep D₁ D₂ k) :
    D₂.rowMoment + (k + 1) = D₁.rowMoment := by
  obtain ⟨i, j, hi, hj, hk, hbotL, _, _, _, htopR, hD₂⟩ := h
  rw [PipeDream.rowMoment_def, PipeDream.rowMoment_def, hD₂,
    Finset.sum_insert fun hm ↦ htopR (Finset.mem_of_mem_erase hm)]
  have hsum := Finset.add_sum_erase D₁.crossings (fun p : Fin n × Fin n ↦ p.1.val) hbotL
  dsimp only at hsum ⊢; omega

private lemma rowMoment_le_of_reflTransGen_ladderMove {n : ℕ} {D₁ D₂ : PipeDream n}
    (h : Relation.ReflTransGen LadderMove D₁ D₂) : D₂.rowMoment ≤ D₁.rowMoment := by
  induction h with
  | refl => exact le_rfl
  | tail _ hm ih => obtain ⟨_, hstep⟩ := hm; have := rowMoment_add_of_ladderStep hstep; omega

private lemma eq_of_reflTransGen_ladderMove_of_rowMoment_eq {n : ℕ} {D₁ D₂ : PipeDream n}
    (h : Relation.ReflTransGen LadderMove D₁ D₂) (hm : D₂.rowMoment = D₁.rowMoment) :
    D₁ = D₂ := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨A, ⟨k, hstep⟩, htail⟩
  · rfl
  · have h1 := rowMoment_add_of_ladderStep hstep
    have h2 := rowMoment_le_of_reflTransGen_ladderMove htail
    omega

private lemma rowWeight_insert_erase {n : ℕ} {D₁ D₂ : PipeDream n} {i j : ℕ}
    (hi : i < n) (hj : j + 1 < n) (hk : 1 ≤ i)
    (htopR : (⟨i - 1, by omega⟩, ⟨j + 1, hj⟩) ∉ D₁.crossings)
    (hD₂ : D₂.crossings = insert (⟨i - 1, by omega⟩, ⟨j + 1, hj⟩)
      (D₁.crossings.erase (⟨i, hi⟩, ⟨j, by omega⟩))) :
    (∀ r < i - 1, D₂.rowWeight r = D₁.rowWeight r) ∧
      D₂.rowWeight (i - 1) = D₁.rowWeight (i - 1) + 1 := by
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · rw [PipeDream.rowWeight_apply, PipeDream.rowWeight_apply, hD₂]; congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨hp, hpr⟩ ↦ ⟨hp.elim (fun h ↦ by rw [h] at hpr; dsimp at hpr; omega) And.right,
        hpr⟩,
      fun ⟨hp, hpr⟩ ↦ ⟨Or.inr ⟨fun h ↦ by rw [h] at hpr; dsimp at hpr; omega, hp⟩, hpr⟩⟩
  · rw [PipeDream.rowWeight_apply, PipeDream.rowWeight_apply, hD₂]
    have hfilt : (insert (⟨i - 1, by omega⟩, ⟨j + 1, hj⟩)
        (D₁.crossings.erase (⟨i, hi⟩, ⟨j, by omega⟩))).filter (fun p ↦ p.1.val = i - 1) =
        insert (⟨i - 1, by omega⟩, ⟨j + 1, hj⟩)
          (D₁.crossings.filter fun p ↦ p.1.val = i - 1) := by
      ext p; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun ⟨hp, hpr⟩ ↦ hp.elim (fun h ↦ Or.inl (by simpa using h))
          fun ⟨_, hp'⟩ ↦ Or.inr ⟨hp', hpr⟩, fun hp ↦ ?_⟩
      rcases hp with rfl | ⟨hp', hpr⟩
      · exact ⟨Or.inl rfl, rfl⟩
      · exact ⟨Or.inr ⟨fun h ↦ by rw [h] at hpr; dsimp at hpr; omega, hp'⟩, hpr⟩
    rw [hfilt, Finset.card_insert_of_notMem fun hm ↦ htopR (Finset.mem_filter.mp hm).1]

/-- **Single-monomial criterion**: over any nontrivial commutative ring $R$, the single Schubert
polynomial $\mathfrak{S}_w(x)$ is a single monic monomial if and only if $w$ is dominant. -/
theorem isSingleMonomial_schubertPoly_iff_isDominant {R : Type*} [CommRing R] [Nontrivial R]
    {w : SymmInf} : IsSingleMonomial (schubertPoly R w) ↔ IsDominant w := by
  refine ⟨fun hmono ↦ ?_, isSingleMonomial_schubertPoly_of_isDominant⟩
  by_contra hndom
  rw [isDominant_iff_succ_le] at hndom
  push Not at hndom
  obtain ⟨i, hi_lt⟩ := hndom
  obtain ⟨n, hw⟩ := exists_mem_symmSubgroup w
  have hi1_lt : i + 1 < n := by_contra fun hge ↦ by
    have := lehmerCode_eq_zero_of_mem_symmSubgroup hw (Nat.le_of_not_lt hge); omega
  set j := lehmerCode w (i + 1) - 1
  have hj_bd : lehmerCode w (i + 1) < n - (i + 1) := lehmerCode_lt_of_mem_symmSubgroup hw hi1_lt
  set D₀ := bottomPipeDream hw
  let botL : Fin n × Fin n := (⟨i + 1, hi1_lt⟩, ⟨j, by omega⟩)
  let topR : Fin n × Fin n := (⟨i, by omega⟩, ⟨j + 1, by omega⟩)
  let D₁ : PipeDream n := ⟨insert topR (D₀.crossings.erase botL), fun p hp ↦
    (Finset.mem_insert.mp hp).elim (fun h ↦ by rw [h]; dsimp [topR]; omega)
      fun hp' ↦ D₀.mem_upper p (Finset.mem_of_mem_erase hp')⟩
  have hbotL_mem : botL ∈ D₀.crossings :=
    (mem_crossings_bottomPipeDream hw).mpr (by dsimp [botL]; omega)
  have htopR_not : topR ∉ D₀.crossings := fun h ↦ by
    have := (mem_crossings_bottomPipeDream hw).mp h; dsimp [topR] at this; omega
  have hstep₁ : SimpleLadderStep D₀ D₁ :=
    ⟨i + 1, j, hi1_lt, by omega, by omega, hbotL_mem,
      fun h ↦ by have := (mem_crossings_bottomPipeDream hw).mp h; dsimp at this; omega,
      fun _ ht _ ↦ by omega,
      fun h ↦ by have := (mem_crossings_bottomPipeDream hw).mp h; dsimp at this; omega,
      htopR_not, rfl⟩
  have hD₁_mem : D₁ ∈ reducedPipeDreams n w :=
    (mem_reducedPipeDreams_iff_reflTransGen_ladderMove hw D₁).mpr
      (Relation.ReflTransGen.single ⟨0, hstep₁⟩)
  have hm₁ : D₁.rowMoment + 1 = D₀.rowMoment := rowMoment_add_of_ladderStep hstep₁
  have ⟨hrow₁_lt, hrow₁_eq⟩ := rowWeight_insert_erase (D₁ := D₀) (D₂ := D₁)
    hi1_lt (by omega) (by omega) htopR_not rfl
  rw [Nat.add_sub_cancel] at hrow₁_lt hrow₁_eq
  have hfilt : (reducedPipeDreams n w).filter (fun D ↦ D.rowWeight = D₁.rowWeight) = {D₁} := by
    ext D'
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hD', hwt⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hD₁_mem, rfl⟩⟩
    have hm' : D'.rowMoment = D₁.rowMoment := by
      rw [D'.rowMoment_eq_sum_rowWeight, D₁.rowMoment_eq_sum_rowWeight, hwt]
    have hgen : Relation.ReflTransGen LadderMove D₀ D' :=
      (mem_reducedPipeDreams_iff_reflTransGen_ladderMove hw D').mp hD'
    have hstep' : SimpleLadderStep D₀ D' := by
      rcases Relation.ReflTransGen.cases_head hgen with rfl | ⟨A, ⟨k, hs⟩, htail⟩
      · omega
      · have hs_m := rowMoment_add_of_ladderStep hs
        have htail_m := rowMoment_le_of_reflTransGen_ladderMove htail
        obtain rfl : k = 0 := by omega
        obtain rfl : A = D' := eq_of_reflTransGen_ladderMove_of_rowMoment_eq htail (by omega)
        exact hs
    obtain ⟨i', j', hi', hj', hk', hbotL', hbotR', _, _, htopR', hD'_eq⟩ := hstep'
    have ⟨hrow'_lt, hrow'_eq⟩ := rowWeight_insert_erase hi' hj' hk' htopR' hD'_eq
    have hi'_eq : i' - 1 = i := by
      rcases lt_trichotomy (i' - 1) i with hlt | heq | hgt
      · have h1 := hrow₁_lt (i' - 1) hlt
        rw [← hwt, hrow'_eq] at h1; omega
      · exact heq
      · have h1 := hrow'_lt i hgt
        rw [hwt, hrow₁_eq] at h1; omega
    obtain rfl : i' = i + 1 := by omega
    rw [mem_crossings_bottomPipeDream hw] at hbotL' hbotR'
    dsimp only at hbotL' hbotR'
    obtain rfl : j' = j := by omega
    exact PipeDream.ext (by rw [hD'_eq]; rfl)
  have hcoeff1 : (schubertPoly R w).coeff D₁.rowWeight = 1 := by
    rw [coeff_schubertPoly_eq_card_reducedPipeDreams hw, hfilt, Finset.card_singleton, Nat.cast_one]
  obtain ⟨m, hm⟩ := hmono
  have h1 := congrArg (fun p : MvPolynomial ℕ R ↦ p.coeff (lehmerCode w)) hm
  have h2 := congrArg (fun p : MvPolynomial ℕ R ↦ p.coeff D₁.rowWeight) hm
  rw [coeff_schubertPoly_lehmerCode, MvPolynomial.coeff_monomial] at h1
  rw [hcoeff1, MvPolynomial.coeff_monomial] at h2
  simp at h1 h2
  have hwt_eq : D₁.rowWeight = lehmerCode w := h2.trans h1.symm
  rw [hwt_eq, rowWeight_bottomPipeDream hw] at hrow₁_eq
  omega

/-- Concrete witness: $\mathfrak{S}_{4132}(x) = x_0^3 x_2 + x_0^3 x_1$ over $\mathbb{Z}$. -/
theorem schubertPoly_int_perm4132 :
    schubertPoly ℤ perm4132 =
      MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2 + MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 := by
  have hne : pipeDream4132Bot ≠ pipeDream4132Top := by decide
  rw [schubertPoly_eq_sum_reducedPipeDreams perm4132_mem_symmSubgroup,
    reducedPipeDreams_perm4132.1, Finset.sum_pair hne, PipeDream.weight_eq_prod_X,
    PipeDream.weight_eq_prod_X]
  have hbot : pipeDream4132Bot.crossings = {(0, 0), (0, 1), (0, 2), (2, 0)} := rfl
  have htop : pipeDream4132Top.crossings = {(0, 0), (0, 1), (0, 2), (1, 1)} := rfl
  rw [hbot, htop]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton,
    Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton]
  change (MvPolynomial.X 0 * (MvPolynomial.X 0 * (MvPolynomial.X 0 * MvPolynomial.X 2))) +
    (MvPolynomial.X 0 * (MvPolynomial.X 0 * (MvPolynomial.X 0 * MvPolynomial.X 1))) = _
  ring

/-- Concrete negative witness: $\mathfrak{S}_{4132}(x)$ is not a single monic monomial. -/
theorem not_isSingleMonomial_schubertPoly_perm4132 :
    ¬ IsSingleMonomial (schubertPoly ℤ perm4132) := by
  rintro ⟨m, hm⟩
  rw [schubertPoly_int_perm4132] at hm
  let m₁ : ℕ →₀ ℕ := Finsupp.single 0 3 + Finsupp.single 2 1
  let m₂ : ℕ →₀ ℕ := Finsupp.single 0 3 + Finsupp.single 1 1
  have hne : m₁ ≠ m₂ := fun h ↦ by
    have := congrFun (congrArg DFunLike.coe h) 1; simp [m₁, m₂] at this
  have hx1 : (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2 : MvPolynomial ℕ ℤ) =
      MvPolynomial.monomial m₁ 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  have hx2 : (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 : MvPolynomial ℕ ℤ) =
      MvPolynomial.monomial m₂ 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [hx1, hx2] at hm
  have h1 := congrArg (fun p : MvPolynomial ℕ ℤ ↦ p.coeff m₁) hm
  have h2 := congrArg (fun p : MvPolynomial ℕ ℤ ↦ p.coeff m₂) hm
  simp only [AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_monomial,
    hne, hne.symm, ↓reduceIte, add_zero, zero_add] at h1 h2
  simp at h1 h2
  exact hne (h1.trans h2.symm)

end ConsequencesAndWitnesses

end Combinatorics.DoubleSchubert
