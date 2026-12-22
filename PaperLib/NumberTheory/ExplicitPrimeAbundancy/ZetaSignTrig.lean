module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignArith

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFixedPoint

/-!
# Pure-`Nat` Quarter-Wave Trigonometric Evaluators and Balanced Term Table

This module implements pure-`Nat` quarter-wave cosine and sine evaluators (`cosOnlyNat`,
`cosSinNat`) together with the precomputed balanced binary table (`masterTree`) for `k = 1..128`,
and proves their (under standard Lean axioms) error bounds and finite-sum folding identities.
-/

open Real Set

namespace ExplicitPrimeAbundancy

public section

/-! ### 1. Pure-`Nat` quarter-wave cosine/sine evaluators -/

/-- Degree-6 quarter-wave cosine approximation on `[0, π / 4]` scaled by `signS`. -/
@[expose] def cosQtrDeg6 (r : ℕ) : ℕ :=
  let r2 := (r * r) / signS
  let r4 := (r2 * r2) / signS
  let r6 := (r4 * r2) / signS
  signS + r4 / 24 - r2 / 2 - r6 / 720

/-- Degree-8 quarter-wave cosine approximation on `[0, π / 4]` scaled by `signS`. -/
@[expose] def cosQtrDeg8 (r : ℕ) : ℕ :=
  let r2 := (r * r) / signS
  let r4 := (r2 * r2) / signS
  let r6 := (r4 * r2) / signS
  let r8 := (r4 * r4) / signS
  signS + r4 / 24 + r8 / 40320 - r2 / 2 - r6 / 720

/-- Degree-7 quarter-wave sine approximation on `[0, π / 4]` scaled by `signS`. -/
@[expose] def sinQtrDeg7 (r : ℕ) : ℕ :=
  let r2 := (r * r) / signS
  let r3 := (r2 * r) / signS
  let r5 := (r2 * r3) / signS
  let r7 := (r2 * r5) / signS
  r + r5 / 120 - r3 / 6 - r7 / 5040

/-- Signed fixed-point cosine approximation `(isNonneg, absCosS)` for `angL / signSL`. -/
@[expose] def cosOnlyNat (angL : ℕ) : Bool × ℕ :=
  let xS := (angL % signTwoPiL) / signSPerL
  let q := xS / signHalfPiS
  let rem := xS % signHalfPiS
  if q == 0 then
    (true, if rem ≤ signQtrPiS then cosQtrDeg6 rem else sinQtrDeg7 (signHalfPiS - rem))
  else if q == 1 then
    (false, if rem ≤ signQtrPiS then sinQtrDeg7 rem else cosQtrDeg6 (signHalfPiS - rem))
  else if q == 2 then
    (false, if rem ≤ signQtrPiS then cosQtrDeg6 rem else sinQtrDeg7 (signHalfPiS - rem))
  else
    (true, if rem ≤ signQtrPiS then sinQtrDeg7 rem else cosQtrDeg6 (signHalfPiS - rem))

/-- Signed fixed-point `(cosPos, cosAbsS, sinPos, sinAbsS)` approximation for `angL / signSL`. -/
@[expose] def cosSinNat (angL : ℕ) : Bool × ℕ × Bool × ℕ :=
  let xS := (angL % signTwoPiL) / signSPerL
  let q := xS / signHalfPiS
  let rem := xS % signHalfPiS
  let c0 := if rem ≤ signQtrPiS then cosQtrDeg8 rem else sinQtrDeg7 (signHalfPiS - rem)
  let s0 := if rem ≤ signQtrPiS then sinQtrDeg7 rem else cosQtrDeg8 (signHalfPiS - rem)
  if q == 0 then (true, c0, true, s0)
  else if q == 1 then (false, s0, true, c0)
  else if q == 2 then (false, c0, false, s0)
  else (true, s0, false, c0)

/-! ### 2. Balanced binary term table for `k = 1..128` -/

/-- Balanced binary tree storing precomputed `(k, k^2, logRatNat k 1, ⌊signS / √k⌋)` entries. -/
inductive TermTree
  | leaf (k k2 lk isk : ℕ)
  | node (lo hi : ℕ) (l r : TermTree)

/-- Fold a `(pos, neg)` term evaluator over all leaves `k ≤ N` in a `TermTree`. -/
@[expose] def treeFold2 (N : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) : TermTree → ℕ × ℕ
  | .leaf k k2 lk isk => if k ≤ N then f k k2 lk isk else (0, 0)
  | .node lo _ l r =>
    if N < lo then (0, 0)
    else
      let (lp, ln) := treeFold2 N f l
      let (rp, rn) := treeFold2 N f r
      (lp + rp, ln + rn)

/-- Fold a `(rePos, reNeg, imPos, imNeg)` term evaluator over all leaves `k ≤ N` in a `TermTree`. -/
@[expose] def treeFold4 (N : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) :
    TermTree → ℕ × ℕ × ℕ × ℕ
  | .leaf k k2 lk isk => if k ≤ N then f k k2 lk isk else (0, 0, 0, 0)
  | .node lo _ l r =>
    if N < lo then (0, 0, 0, 0)
    else
      let (lrp, lrn, lip, lin) := treeFold4 N f l
      let (rrp, rrn, rip, rin) := treeFold4 N f r
      (lrp + rrp, lrn + rrn, lip + rip, lin + rin)

/-- Look up the `(k, k^2, lk, isk)` tuple for index `target` inside a `TermTree`. -/
@[expose] def treeLookup (target : ℕ) : TermTree → ℕ × ℕ × ℕ × ℕ
  | .leaf k k2 lk isk => (k, k2, lk, isk)
  | .node lo hi l r =>
    let mid := (lo + hi) / 2
    if target ≤ mid then treeLookup target l else treeLookup target r

/-- Boolean validator verifying that a `TermTree` covers `[a, b]` with exact precomputed entries. -/
@[expose] def checkTermTree : TermTree → ℕ → ℕ → Bool
  | .leaf k k2 lk isk, a, b =>
    a == b && k == a && k2 == k * k && lk == logRatNat k 1 &&
      decide (isk * isk ≤ signS * signS / k) &&
      decide (signS * signS / k < (isk + 1) * (isk + 1))
  | .node lo hi l r, a, b =>
    lo == a && hi == b && a < b &&
      checkTermTree l a ((a + b) / 2) && checkTermTree r ((a + b) / 2 + 1) b

@[simp]
theorem treeLookup_leaf (target k k2 lk isk : ℕ) :
    treeLookup target (.leaf k k2 lk isk) = (k, k2, lk, isk) := rfl

/-- Precomputed balanced binary table for `k = 1..128` verified by `masterTree_valid`. -/
@[expose] def masterTree : TermTree :=
  (.node 1 128
   (.node 1 64
    (.node 1 32
     (.node 1 16
      (.node 1 8
       (.node 1 4
        (.node 1 2
          (.leaf 1 1 0 100000000)
          (.leaf 2 4 6931471805587 70710678))
        (.node 3 4
          (.leaf 3 9 10986122886661 57735026)
          (.leaf 4 16 13862943611174 50000000)))
       (.node 5 8
        (.node 5 6
          (.leaf 5 25 16094379124312 44721359)
          (.leaf 6 36 17917594692248 40824829))
        (.node 7 8
          (.leaf 7 49 19459101490519 37796447)
          (.leaf 8 64 20794415416761 35355339))))
      (.node 9 16
       (.node 9 12
        (.node 9 10
          (.leaf 9 81 21972245773322 33333333)
          (.leaf 10 100 23025850929899 31622776))
        (.node 11 12
          (.leaf 11 121 23978952727940 30151134)
          (.leaf 12 144 24849066497835 28867513)))
       (.node 13 16
        (.node 13 14
          (.leaf 13 169 25649493574569 27735009)
          (.leaf 14 196 26390573296106 26726124))
        (.node 15 16
          (.leaf 15 225 27080502010975 25819888)
          (.leaf 16 256 27725887222348 25000000)))))
     (.node 17 32
      (.node 17 24
       (.node 17 20
        (.node 17 18
          (.leaf 17 289 28332133440511 24253562)
          (.leaf 18 324 28903717578909 23570226))
        (.node 19 20
          (.leaf 19 361 29444389791611 22941573)
          (.leaf 20 400 29957322735486 22360679)))
       (.node 21 24
        (.node 21 22
          (.leaf 21 441 30445224377180 21821789)
          (.leaf 22 484 30910424533527 21320071))
        (.node 23 24
          (.leaf 23 529 31354942159235 20851441)
          (.leaf 24 576 31780538303422 20412414))))
      (.node 25 32
       (.node 25 28
        (.node 25 26
          (.leaf 25 625 32188758248624 20000000)
          (.leaf 26 676 32580965380156 19611613))
        (.node 27 28
          (.leaf 27 729 32958368659985 19245008)
          (.leaf 28 784 33322045101693 18898223)))
       (.node 29 32
        (.node 29 30
          (.leaf 29 841 33672958299805 18569533)
          (.leaf 30 900 34011973816562 18257418))
        (.node 31 32
          (.leaf 31 961 34339872044791 17960530)
          (.leaf 32 1024 34657359027935 17677669))))))
    (.node 33 64
     (.node 33 48
      (.node 33 40
       (.node 33 36
        (.node 33 34
          (.leaf 33 1089 34965075614601 17407765)
          (.leaf 34 1156 35263605246098 17149858))
        (.node 35 36
          (.leaf 35 1225 35553480614829 16903085)
          (.leaf 36 1296 35835189384496 16666666)))
       (.node 37 40
        (.node 37 38
          (.leaf 37 1369 36109179126377 16439898)
          (.leaf 38 1444 36375861597198 16222142))
        (.node 39 40
          (.leaf 39 1521 36635616461230 16012815)
          (.leaf 40 1600 36888794541073 15811388))))
      (.node 41 48
       (.node 41 44
        (.node 41 42
          (.leaf 41 1681 37135720666977 15617376)
          (.leaf 42 1764 37376696182767 15430334))
        (.node 43 44
          (.leaf 43 1849 37612001156867 15249857)
          (.leaf 44 1936 37841896339114 15075567)))
       (.node 45 48
        (.node 45 46
          (.leaf 45 2025 38066624897634 14907119)
          (.leaf 46 2116 38286413964822 14744195))
        (.node 47 48
          (.leaf 47 2209 38501476017032 14586499)
          (.leaf 48 2304 38712010109009 14433756)))))
     (.node 49 64
      (.node 49 56
       (.node 49 52
        (.node 49 50
          (.leaf 49 2401 38918202981037 14285714)
          (.leaf 50 2500 39120230054211 14142135))
        (.node 51 52
          (.leaf 51 2601 39318256327173 14002800)
          (.leaf 52 2704 39512437185743 13867504)))
       (.node 53 56
        (.node 53 54
          (.leaf 53 2809 39702919135450 13736056)
          (.leaf 54 2916 39889840465572 13608276))
        (.node 55 56
          (.leaf 55 3025 40073331852254 13483997)
          (.leaf 56 3136 40253516907280 13363062))))
      (.node 57 64
       (.node 57 60
        (.node 57 58
          (.leaf 57 3249 40430512678272 13245323)
          (.leaf 58 3364 40604430105392 13130643))
        (.node 59 60
          (.leaf 59 3481 40775374438985 13018891)
          (.leaf 60 3600 40943445622149 12909944)))
       (.node 61 64
        (.node 61 62
          (.leaf 61 3721 41108738641659 12803687)
          (.leaf 62 3844 41271343850378 12700012))
        (.node 63 64
          (.leaf 63 3969 41431347263842 12598815)
          (.leaf 64 4096 41588830833522 12500000)))))))
   (.node 65 128
    (.node 65 96
     (.node 65 80
      (.node 65 72
       (.node 65 68
        (.node 65 66
          (.leaf 65 4225 41743872698879 12403473)
          (.leaf 66 4356 41896547420188 12309149))
        (.node 67 68
          (.leaf 67 4489 42046926193833 12216944)
          (.leaf 68 4624 42195077051685 12126781)))
       (.node 69 72
        (.node 69 70
          (.leaf 69 4761 42341065045896 12038585)
          (.leaf 70 4900 42484952420416 11952286))
        (.node 71 72
          (.leaf 71 5041 42626798770337 11867816)
          (.leaf 72 5184 42766661190083 11785113))))
      (.node 73 80
       (.node 73 76
        (.node 73 74
          (.leaf 73 5329 42904594411406 11704114)
          (.leaf 74 5476 43040650931964 11624763))
        (.node 75 76
          (.leaf 75 5625 43174881135285 11547005)
          (.leaf 76 5776 43307333402785 11470786)))
       (.node 77 80
        (.node 77 78
          (.leaf 77 5929 43438054218458 11396057)
          (.leaf 78 6084 43567088266817 11322770))
        (.node 79 80
          (.leaf 79 6241 43694478524592 11250879)
          (.leaf 80 6400 43820266346660 11180339)))))
     (.node 81 96
      (.node 81 88
       (.node 81 84
        (.node 81 82
          (.leaf 81 6561 43944491546646 11111111)
          (.leaf 82 6724 44067192472564 11043152))
        (.node 83 84
          (.leaf 83 6889 44188406077888 10976425)
          (.leaf 84 7056 44308167988354 10910894)))
       (.node 85 88
        (.node 85 86
          (.leaf 85 7225 44426512564825 10846522)
          (.leaf 86 7396 44543472962454 10783277))
        (.node 87 88
          (.leaf 87 7569 44659081186464 10721125)
          (.leaf 88 7744 44773368144701 10660035))))
      (.node 89 96
       (.node 89 92
        (.node 89 90
          (.leaf 89 7921 44886363697241 10599978)
          (.leaf 90 8100 44998096703221 10540925))
        (.node 91 92
          (.leaf 91 8281 45108595065088 10482848)
          (.leaf 92 8464 45217885770409 10425720)))
       (.node 93 96
        (.node 93 94
          (.leaf 93 8649 45325994931452 10369516)
          (.leaf 94 8836 45432947822619 10314212))
        (.node 95 96
          (.leaf 95 9025 45538768915924 10259783)
          (.leaf 96 9216 45643481914596 10206207))))))
    (.node 97 128
     (.node 97 112
      (.node 97 104
       (.node 97 100
        (.node 97 98
          (.leaf 97 9409 45747109784951 10153461)
          (.leaf 98 9604 45849674786624 10101525))
        (.node 99 100
          (.leaf 99 9801 45951198501263 10050378)
          (.leaf 100 10000 46051701859798 10000000)))
       (.node 101 104
        (.node 101 102
          (.leaf 101 10201 46151205168330 9950371)
          (.leaf 102 10404 46249728132760 9901475))
        (.node 103 104
          (.leaf 103 10609 46347289882213 9853292)
          (.leaf 104 10816 46443908991330 9805806))))
      (.node 105 112
       (.node 105 108
        (.node 105 106
          (.leaf 105 11025 46539603501493 9759000)
          (.leaf 106 11236 46634390941037 9712858))
        (.node 107 108
          (.leaf 107 11449 46728288344535 9667364)
          (.leaf 108 11664 46821312271159 9622504)))
       (.node 109 112
        (.node 109 110
          (.leaf 109 11881 46913478822207 9578262)
          (.leaf 110 12100 47004803657841 9534625))
        (.node 111 112
          (.leaf 111 12321 47095302013040 9491579)
          (.leaf 112 12544 47184988712867 9449111)))))
     (.node 113 128
      (.node 113 120
       (.node 113 116
        (.node 113 114
          (.leaf 113 12769 47273878187040 9407208)
          (.leaf 114 12996 47361984483859 9365858))
        (.node 115 116
          (.leaf 115 13225 47449321283548 9325048)
          (.leaf 116 13456 47535901910979 9284766)))
       (.node 117 120
        (.node 117 118
          (.leaf 117 13689 47621739347894 9245003)
          (.leaf 118 13924 47706846244572 9205746))
        (.node 119 120
          (.leaf 119 14161 47791234931030 9166984)
          (.leaf 120 14400 47874917427736 9128709))))
      (.node 121 128
       (.node 121 124
        (.node 121 122
          (.leaf 121 14641 47957905455883 9090909)
          (.leaf 122 14884 48040210447246 9053574))
        (.node 123 124
          (.leaf 123 15129 48121843553639 9016696)
          (.leaf 124 15376 48202815655965 8980265)))
       (.node 125 128
        (.node 125 126
          (.leaf 125 15625 48283137372938 8944271)
          (.leaf 126 15876 48362819069429 8908708))
        (.node 127 128
          (.leaf 127 16129 48441870864500 8873565)
          (.leaf 128 16384 48520302639109 8838834))))))))

/-! ### 3. Verified quarter-wave and full-angle cosine/sine bounds -/

private lemma cosSinQtr_setup {r : ℕ} (hr : r ≤ signQtrPiS) :
    let x : ℝ := (r : ℝ) / (signS : ℝ)
    let r2 := (r * r) / signS
    (0 : ℝ) < (signS : ℝ) ∧ r ≤ signS ∧ 0 ≤ x ∧ x ≤ 7854 / 10000 ∧ x ≤ 1 ∧
      r2 ≤ signS ∧ (r2 : ℝ) / (signS : ℝ) ≤ 1 ∧
      |(r : ℝ) / (signS : ℝ) - x| ≤ 0 / (signS : ℝ) ∧
      |(r2 : ℝ) / (signS : ℝ) - x ^ 2| ≤ 1 / (signS : ℝ) := by
  intro x r2
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  have hrS : r ≤ signS := hr.trans (by norm_num [signQtrPiS_def, signS_def])
  have hx0 : 0 ≤ x := by positivity
  have hx8 : x ≤ 7854 / 10000 := by
    have : (r : ℝ) ≤ 78539816 := by exact_mod_cast hr
    rw [div_le_iff₀ hS]; norm_num [signS_def] at *; linarith
  have hx1 : x ≤ 1 := by linarith
  have hr2_le : r2 ≤ signS := mulDivS_le_S hrS hrS
  have hr2_R : (r2 : ℝ) / (signS : ℝ) ≤ 1 := (div_le_one hS).mpr (by exact_mod_cast hr2_le)
  have hx_err : |(r : ℝ) / (signS : ℝ) - x| ≤ 0 / (signS : ℝ) := by simp [x]
  have e2 : |(r2 : ℝ) / (signS : ℝ) - x ^ 2| ≤ 1 / (signS : ℝ) := by
    convert mulDivS_err hx_err hx_err hx0 hx1 hx1 using 2 <;> ring
  exact ⟨hS, hrS, hx0, hx8, hx1, hr2_le, hr2_R, hx_err, e2⟩

private lemma cosQtrDeg6_bounds {r : ℕ} (hr : r ≤ signQtrPiS) :
    |(cosQtrDeg6 r : ℝ) / (signS : ℝ) - Real.cos ((r : ℝ) / (signS : ℝ))| ≤
      365 / (signS : ℝ) := by
  obtain ⟨hS, _, hx0, hx8, hx1, hr2_le, hr2_R, _, e2⟩ := cosSinQtr_setup hr
  set x : ℝ := (r : ℝ) / (signS : ℝ)
  set r2 := (r * r) / signS; set r4 := (r2 * r2) / signS; set r6 := (r4 * r2) / signS
  have hr4_le : r4 ≤ signS := mulDivS_le_S hr2_le hr2_le
  have hr6_le : r6 ≤ signS := mulDivS_le_S hr4_le hr2_le
  have hno_uf1 : r2 / 2 ≤ signS + r4 / 24 :=
    (Nat.div_le_self r2 2).trans (hr2_le.trans (Nat.le_add_right _ _))
  have hno_uf2 : r6 / 720 ≤ signS + r4 / 24 - r2 / 2 := by
    have h1 : r2 / 2 ≤ signS / 2 := Nat.div_le_div_right hr2_le
    have h2 : r6 / 720 ≤ signS / 720 := Nat.div_le_div_right hr6_le
    have h3 : signS / 720 + signS / 2 ≤ signS := by norm_num [signS_def]
    exact Nat.le_sub_of_add_le ((Nat.add_le_add h2 h1).trans (h3.trans (Nat.le_add_right _ _)))
  have e4 : |(r4 : ℝ) / (signS : ℝ) - x ^ 4| ≤ 3 / (signS : ℝ) := by
    convert mulDivS_err e2 e2 (sq_nonneg x) (by nlinarith) hr2_R using 2 <;> ring
  have e6 : |(r6 : ℝ) / (signS : ℝ) - x ^ 6| ≤ 5 / (signS : ℝ) := by
    convert mulDivS_err e4 e2 (by positivity) (pow_le_one₀ hx0 hx1) hr2_R using 2 <;> ring
  have d2 := abs_le.mp (divConst_err (k := 2) (by norm_num) e2)
  have d4 := abs_le.mp (divConst_err (k := 24) (by norm_num) e4)
  have d6 := abs_le.mp (divConst_err (k := 720) (by norm_num) e6)
  have hcast : (cosQtrDeg6 r : ℝ) / (signS : ℝ) =
      1 + ((r4 / 24 : ℕ) : ℝ) / (signS : ℝ) - ((r2 / 2 : ℕ) : ℝ) / (signS : ℝ) -
        ((r6 / 720 : ℕ) : ℝ) / (signS : ℝ) := by
    simp only [cosQtrDeg6]
    rw [Nat.cast_sub hno_uf2, Nat.cast_sub hno_uf1, Nat.cast_add]
    field_simp [hS.ne']
  have htay := (PaperLib.NumberTheory.ExplicitPrimeAbundancy.cos_sin_taylor_bounds hx0 hx1).1
  have hrem : x ^ 8 / 40320 ≤ 360 / (signS : ℝ) := by
    have hp : x ^ 8 ≤ (7854 / 10000 : ℝ) ^ 8 := pow_le_pow_left₀ hx0 hx8 8
    have hn : (7854 / 10000 : ℝ) ^ 8 / 40320 ≤ 360 / (signS : ℝ) := by norm_num [signS_def]
    linarith
  have hS_eq : (signS : ℝ) = 10 ^ 8 := by norm_num [signS_def]
  rw [hcast, abs_le]
  norm_num at d2 d4 d6
  rw [hS_eq] at d2 d4 d6 hrem ⊢
  constructor <;> linarith [htay.1, htay.2]

private lemma cosQtrDeg8_bounds {r : ℕ} (hr : r ≤ signQtrPiS) :
    |(cosQtrDeg8 r : ℝ) / (signS : ℝ) - Real.cos ((r : ℝ) / (signS : ℝ))| ≤
      9 / (signS : ℝ) := by
  obtain ⟨hS, _, hx0, hx8, hx1, hr2_le, hr2_R, _, e2⟩ := cosSinQtr_setup hr
  set x : ℝ := (r : ℝ) / (signS : ℝ)
  set r2 := (r * r) / signS; set r4 := (r2 * r2) / signS
  set r6 := (r4 * r2) / signS; set r8 := (r4 * r4) / signS
  have hr4_le : r4 ≤ signS := mulDivS_le_S hr2_le hr2_le
  have hr6_le : r6 ≤ signS := mulDivS_le_S hr4_le hr2_le
  have hr4_R : (r4 : ℝ) / (signS : ℝ) ≤ 1 := (div_le_one hS).mpr (by exact_mod_cast hr4_le)
  have hno_uf1 : r2 / 2 ≤ signS + r4 / 24 + r8 / 40320 :=
    (Nat.div_le_self r2 2).trans
      (hr2_le.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hno_uf2 : r6 / 720 ≤ signS + r4 / 24 + r8 / 40320 - r2 / 2 := by
    have h1 : r2 / 2 ≤ signS / 2 := Nat.div_le_div_right hr2_le
    have h2 : r6 / 720 ≤ signS / 720 := Nat.div_le_div_right hr6_le
    have h3 : signS / 720 + signS / 2 ≤ signS := by norm_num [signS_def]
    exact Nat.le_sub_of_add_le
      ((Nat.add_le_add h2 h1).trans
        (h3.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have e4 : |(r4 : ℝ) / (signS : ℝ) - x ^ 4| ≤ 3 / (signS : ℝ) := by
    convert mulDivS_err e2 e2 (sq_nonneg x) (by nlinarith) hr2_R using 2 <;> ring
  have e6 : |(r6 : ℝ) / (signS : ℝ) - x ^ 6| ≤ 5 / (signS : ℝ) := by
    convert mulDivS_err e4 e2 (by positivity) (pow_le_one₀ hx0 hx1) hr2_R using 2 <;> ring
  have e8 : |(r8 : ℝ) / (signS : ℝ) - x ^ 8| ≤ 7 / (signS : ℝ) := by
    convert mulDivS_err e4 e4 (by positivity) (pow_le_one₀ hx0 hx1) hr4_R using 2 <;> ring
  have d2 := abs_le.mp (divConst_err (k := 2) (by norm_num) e2)
  have d4 := abs_le.mp (divConst_err (k := 24) (by norm_num) e4)
  have d6 := abs_le.mp (divConst_err (k := 720) (by norm_num) e6)
  have d8 := abs_le.mp (divConst_err (k := 40320) (by norm_num) e8)
  have hcast : (cosQtrDeg8 r : ℝ) / (signS : ℝ) =
      1 + ((r4 / 24 : ℕ) : ℝ) / (signS : ℝ) + ((r8 / 40320 : ℕ) : ℝ) / (signS : ℝ) -
        ((r2 / 2 : ℕ) : ℝ) / (signS : ℝ) - ((r6 / 720 : ℕ) : ℝ) / (signS : ℝ) := by
    simp only [cosQtrDeg8]
    rw [Nat.cast_sub hno_uf2, Nat.cast_sub hno_uf1, Nat.cast_add, Nat.cast_add]
    field_simp [hS.ne']
  have htay := PaperLib.NumberTheory.ExplicitPrimeAbundancy.cos_sin_taylor_bounds hx0 hx1
  have hrem : x ^ 10 / 3628800 ≤ 3 / (signS : ℝ) := by
    have hp : x ^ 10 ≤ (7854 / 10000 : ℝ) ^ 10 := pow_le_pow_left₀ hx0 hx8 10
    have hn : (7854 / 10000 : ℝ) ^ 10 / 3628800 ≤ 3 / (signS : ℝ) := by norm_num [signS_def]
    linarith
  have hS_eq : (signS : ℝ) = 10 ^ 8 := by norm_num [signS_def]
  rw [hcast, abs_le]
  norm_num at d2 d4 d6 d8
  rw [hS_eq] at d2 d4 d6 d8 hrem ⊢
  constructor <;> linarith [htay.1.2, htay.2.1]

private lemma sinQtrDeg7_bounds {r : ℕ} (hr : r ≤ signQtrPiS) :
    |(sinQtrDeg7 r : ℝ) / (signS : ℝ) - Real.sin ((r : ℝ) / (signS : ℝ))| ≤
      38 / (signS : ℝ) := by
  obtain ⟨hS, hrS, hx0, hx8, hx1, hr2_le, _, hx_err, e2⟩ := cosSinQtr_setup hr
  set x : ℝ := (r : ℝ) / (signS : ℝ)
  set r2 := (r * r) / signS; set r3 := (r2 * r) / signS
  set r5 := (r2 * r3) / signS; set r7 := (r2 * r5) / signS
  have hr3_le : r3 ≤ r := Nat.div_le_of_le_mul (Nat.mul_le_mul_right r hr2_le)
  have hr5_le : r5 ≤ r :=
    (Nat.div_le_of_le_mul (Nat.mul_le_mul_right r3 hr2_le)).trans hr3_le
  have hr7_le : r7 ≤ r :=
    (Nat.div_le_of_le_mul (Nat.mul_le_mul_right r5 hr2_le)).trans hr5_le
  have hr3_R : (r3 : ℝ) / (signS : ℝ) ≤ 1 :=
    (div_le_one hS).mpr (by exact_mod_cast (hr3_le.trans hrS))
  have hr5_R : (r5 : ℝ) / (signS : ℝ) ≤ 1 :=
    (div_le_one hS).mpr (by exact_mod_cast (hr5_le.trans hrS))
  have hno_uf1 : r3 / 6 ≤ r + r5 / 120 :=
    (Nat.div_le_self r3 6).trans (hr3_le.trans (Nat.le_add_right _ _))
  have hno_uf2 : r7 / 5040 ≤ r + r5 / 120 - r3 / 6 := by
    have h1 : r3 / 6 ≤ r / 6 := Nat.div_le_div_right hr3_le
    have h2 : r7 / 5040 ≤ r / 5040 := Nat.div_le_div_right hr7_le
    have h3 : r / 5040 + r / 6 ≤ r := by omega
    exact Nat.le_sub_of_add_le ((Nat.add_le_add h2 h1).trans (h3.trans (Nat.le_add_right _ _)))
  have e3 : |(r3 : ℝ) / (signS : ℝ) - x ^ 3| ≤ 2 / (signS : ℝ) := by
    convert mulDivS_err e2 hx_err (sq_nonneg x) (by nlinarith) hx1 using 2 <;> ring
  have e5 : |(r5 : ℝ) / (signS : ℝ) - x ^ 5| ≤ 4 / (signS : ℝ) := by
    convert mulDivS_err e2 e3 (sq_nonneg x) (by nlinarith) hr3_R using 2 <;> ring
  have e7 : |(r7 : ℝ) / (signS : ℝ) - x ^ 7| ≤ 6 / (signS : ℝ) := by
    convert mulDivS_err e2 e5 (sq_nonneg x) (by nlinarith) hr5_R using 2 <;> ring
  have d3 := abs_le.mp (divConst_err (k := 6) (by norm_num) e3)
  have d5 := abs_le.mp (divConst_err (k := 120) (by norm_num) e5)
  have d7 := abs_le.mp (divConst_err (k := 5040) (by norm_num) e7)
  have hcast : (sinQtrDeg7 r : ℝ) / (signS : ℝ) =
      x + ((r5 / 120 : ℕ) : ℝ) / (signS : ℝ) - ((r3 / 6 : ℕ) : ℝ) / (signS : ℝ) -
        ((r7 / 5040 : ℕ) : ℝ) / (signS : ℝ) := by
    simp only [sinQtrDeg7, x]
    rw [Nat.cast_sub hno_uf2, Nat.cast_sub hno_uf1, Nat.cast_add]
    field_simp [hS.ne']
  have htay := (PaperLib.NumberTheory.ExplicitPrimeAbundancy.cos_sin_taylor_bounds hx0 hx1).2.2
  have hrem : x ^ 9 / 362880 ≤ 32 / (signS : ℝ) := by
    have hp : x ^ 9 ≤ (7854 / 10000 : ℝ) ^ 9 := pow_le_pow_left₀ hx0 hx8 9
    have hn : (7854 / 10000 : ℝ) ^ 9 / 362880 ≤ 32 / (signS : ℝ) := by norm_num [signS_def]
    linarith
  have hS_eq : (signS : ℝ) = 10 ^ 8 := by norm_num [signS_def]
  rw [hcast, abs_le]
  norm_num at d3 d5 d7
  rw [hS_eq] at d3 d5 d7 hrem ⊢
  constructor <;> linarith [htay.1, htay.2]

/-- Lipschitz bound `|cos a - cos b| ≤ |a - b|`. -/
theorem abs_cos_sub_cos_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| :=
  PaperLib.NumberTheory.ExplicitPrimeAbundancy.abs_cos_sub_cos_le a b

/-- Lipschitz bound `|sin a - sin b| ≤ |a - b|`. -/
theorem abs_sin_sub_sin_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| :=
  PaperLib.NumberTheory.ExplicitPrimeAbundancy.abs_sin_sub_sin_le a b

private lemma ang_quadrant_reduction {angL : ℕ} (hang : angL ≤ 10 ^ 6 * signSL) :
    let q2 := angL / signTwoPiL
    let xS := (angL % signTwoPiL) / signSPerL
    let q := xS / signHalfPiS
    let rem := xS % signHalfPiS
    q ≤ 3 ∧ rem < signHalfPiS ∧
      |(angL : ℝ) / (signSL : ℝ) -
        ((q2 : ℝ) * (2 * π) + (q : ℝ) * (π / 2) + (rem : ℝ) / (signS : ℝ))| ≤
        3 / (signS : ℝ) := by
  intro q2 xS q rem
  have hS : (0 : ℝ) < (signS : ℝ) := by norm_num [signS_def]
  have hSL : (0 : ℝ) < (signSL : ℝ) := by norm_num [signSL_def]
  have hrem2pi_lt : angL % signTwoPiL < signTwoPiL :=
    Nat.mod_lt angL (by norm_num [signTwoPiL_def])
  have hxS_lt : xS < 4 * signHalfPiS := by
    have h1 : xS ≤ (signTwoPiL - 1) / signSPerL := Nat.div_le_div_right (by omega)
    have h2 : (signTwoPiL - 1) / signSPerL < 4 * signHalfPiS := by
      norm_num [signTwoPiL_def, signSPerL_def, signHalfPiS_def]
    omega
  have hq3 : q ≤ 3 := by
    have : q < 4 := (Nat.div_lt_iff_lt_mul (by norm_num [signHalfPiS_def])).mpr (by linarith)
    omega
  have hrem_lt : rem < signHalfPiS := Nat.mod_lt xS (by norm_num [signHalfPiS_def])
  refine ⟨hq3, hrem_lt, ?_⟩
  have hq2_le : q2 ≤ 160000 := by
    have h1 : angL / signTwoPiL ≤ (10 ^ 6 * signSL) / signTwoPiL := Nat.div_le_div_right hang
    have h2 : (10 ^ 6 * signSL) / signTwoPiL ≤ 160000 := by norm_num [signSL_def, signTwoPiL_def]
    omega
  have hdm1 : (angL : ℝ) / (signSL : ℝ) =
      (q2 : ℝ) * ((signTwoPiL : ℝ) / (signSL : ℝ)) +
        ((angL % signTwoPiL : ℕ) : ℝ) / (signSL : ℝ) := by
    have h := (Nat.div_add_mod angL signTwoPiL).symm
    have hR : (angL : ℝ) = (q2 : ℝ) * (signTwoPiL : ℝ) + ((angL % signTwoPiL : ℕ) : ℝ) := by
      have h' : (angL : ℝ) = ((signTwoPiL * q2 + angL % signTwoPiL : ℕ) : ℝ) :=
        congrArg Nat.cast h
      push_cast at h'; linarith
    rw [hR]; ring
  have hdm2 : (xS : ℝ) / (signS : ℝ) =
      (q : ℝ) * ((signHalfPiS : ℝ) / (signS : ℝ)) + (rem : ℝ) / (signS : ℝ) := by
    have h := (Nat.div_add_mod xS signHalfPiS).symm
    have hR : (xS : ℝ) = (q : ℝ) * (signHalfPiS : ℝ) + (rem : ℝ) := by
      have h' : (xS : ℝ) = ((signHalfPiS * q + rem : ℕ) : ℝ) := congrArg Nat.cast h
      push_cast at h'; linarith
    rw [hR]; ring
  have hxS_lo : (xS : ℝ) / (signS : ℝ) ≤ ((angL % signTwoPiL : ℕ) : ℝ) / (signSL : ℝ) := by
    have hSL_eq : (signSL : ℝ) = (signSPerL : ℝ) * (signS : ℝ) := by
      norm_num [signSL_def, signS_def, signSPerL_def]
    rw [hSL_eq, ← div_div]
    exact div_le_div_of_nonneg_right (natDiv_real_le _ _) hS.le
  have hxS_hi : ((angL % signTwoPiL : ℕ) : ℝ) / (signSL : ℝ) - 1 / (signS : ℝ) ≤
      (xS : ℝ) / (signS : ℝ) := by
    have hSL_eq : (signSL : ℝ) = (signSPerL : ℝ) * (signS : ℝ) := by
      norm_num [signSL_def, signS_def, signSPerL_def]
    rw [hSL_eq, ← div_div, ← sub_div]
    exact div_le_div_of_nonneg_right
      (natDiv_real_gt _ (b := signSPerL) (by norm_num [signSPerL_def])).le hS.le
  have h2pi := abs_le.mp abs_signTwoPiL_sub_two_pi
  have hhpi := abs_le.mp abs_signHalfPiS_sub_pi_div_two
  have hq2R : (q2 : ℝ) ≤ 160000 := by exact_mod_cast hq2_le
  have hqR : (q : ℝ) ≤ 3 := by exact_mod_cast hq3
  have hq2_bd : (160000 : ℝ) * (1 / (5 * (signSL : ℝ))) ≤ 1 / (2 * (signS : ℝ)) := by
    norm_num [signSL_def, signS_def]
  have hS_eq : (signS : ℝ) = 10 ^ 8 := by norm_num [signS_def]
  rw [hdm1, abs_le]
  rw [hS_eq] at hxS_lo hxS_hi hhpi hq2_bd hdm2 ⊢
  constructor <;>
    nlinarith [Nat.cast_nonneg (α := ℝ) q2, Nat.cast_nonneg (α := ℝ) q, hdm2]

/-- Verified cosine error bound for `cosOnlyNat angL` when `angL ≤ 10 ^ 6 * signSL`. -/
theorem cosOnlyNat_bounds {angL : ℕ} (hang : angL ≤ 10 ^ 6 * signSL) :
    |signedVal (cosOnlyNat angL).1 (cosOnlyNat angL).2 / (signS : ℝ) -
      Real.cos ((angL : ℝ) / (signSL : ℝ))| ≤ 369 / (signS : ℝ) := by
  have hred := ang_quadrant_reduction hang
  set q2 := angL / signTwoPiL
  set xS := (angL % signTwoPiL) / signSPerL
  set q := xS / signHalfPiS
  set rem := xS % signHalfPiS
  have hq3 : q ≤ 3 := hred.1
  have hrem_lt : rem < signHalfPiS := hred.2.1
  have hang_err := hred.2.2
  have hcos_shift : |Real.cos ((angL : ℝ) / (signSL : ℝ)) -
      Real.cos ((q : ℝ) * (π / 2) + (rem : ℝ) / (signS : ℝ))| ≤ 3 / (signS : ℝ) := by
    have hper : Real.cos ((q2 : ℝ) * (2 * π) + ((q : ℝ) * (π / 2) + (rem : ℝ) / (signS : ℝ))) =
        Real.cos ((q : ℝ) * (π / 2) + (rem : ℝ) / (signS : ℝ)) := by
      rw [add_comm]
      exact Real.cos_add_nat_mul_two_pi ((q : ℝ) * (π / 2) + (rem : ℝ) / (signS : ℝ)) q2
    rw [← hper]
    refine (abs_cos_sub_cos_le _ _).trans ?_
    simpa [add_assoc] using hang_err
  set vc := if rem ≤ signQtrPiS then cosQtrDeg6 rem else sinQtrDeg7 (signHalfPiS - rem)
  set vs := if rem ≤ signQtrPiS then sinQtrDeg7 rem else cosQtrDeg6 (signHalfPiS - rem)
  have hS_eq : (signS : ℝ) = 10 ^ 8 := by norm_num [signS_def]
  have hvc : |(vc : ℝ) / (signS : ℝ) - Real.cos ((rem : ℝ) / (signS : ℝ))| ≤ 366 / (signS : ℝ) := by
    simp only [vc]
    split_ifs with hle
    · exact (cosQtrDeg6_bounds hle).trans (by norm_num [signS_def])
    · have hcomp : signHalfPiS - rem ≤ signQtrPiS := by
        norm_num [signHalfPiS_def, signQtrPiS_def] at *; omega
      have hsin := sinQtrDeg7_bounds hcomp
      rw [(Real.sin_pi_div_two_sub _).symm]
      have hsub_cast : ((signHalfPiS - rem : ℕ) : ℝ) / (signS : ℝ) =
          (signHalfPiS : ℝ) / (signS : ℝ) - (rem : ℝ) / (signS : ℝ) := by
        rw [Nat.cast_sub hrem_lt.le, sub_div]
      have harg : |((signHalfPiS - rem : ℕ) : ℝ) / (signS : ℝ) -
          (π / 2 - (rem : ℝ) / (signS : ℝ))| ≤ 1 / (2 * (signS : ℝ)) := by
        rw [hsub_cast, show (signHalfPiS : ℝ) / (signS : ℝ) - (rem : ℝ) / (signS : ℝ) -
          (π / 2 - (rem : ℝ) / (signS : ℝ)) = (signHalfPiS : ℝ) / (signS : ℝ) - π / 2 by ring]
        exact abs_signHalfPiS_sub_pi_div_two
      have hlip := (abs_sin_sub_sin_le _ _).trans harg
      have h1 := abs_le.mp hsin; have h2 := abs_le.mp hlip
      rw [abs_le]; rw [hS_eq] at h1 h2 ⊢; constructor <;> linarith
  have hvs : |(vs : ℝ) / (signS : ℝ) - Real.sin ((rem : ℝ) / (signS : ℝ))| ≤ 366 / (signS : ℝ) := by
    simp only [vs]
    split_ifs with hle
    · exact (sinQtrDeg7_bounds hle).trans (by norm_num [signS_def])
    · have hcomp : signHalfPiS - rem ≤ signQtrPiS := by
        norm_num [signHalfPiS_def, signQtrPiS_def] at *; omega
      have hcos := cosQtrDeg6_bounds hcomp
      rw [(Real.cos_pi_div_two_sub _).symm]
      have hsub_cast : ((signHalfPiS - rem : ℕ) : ℝ) / (signS : ℝ) =
          (signHalfPiS : ℝ) / (signS : ℝ) - (rem : ℝ) / (signS : ℝ) := by
        rw [Nat.cast_sub hrem_lt.le, sub_div]
      have harg : |((signHalfPiS - rem : ℕ) : ℝ) / (signS : ℝ) -
          (π / 2 - (rem : ℝ) / (signS : ℝ))| ≤ 1 / (2 * (signS : ℝ)) := by
        rw [hsub_cast, show (signHalfPiS : ℝ) / (signS : ℝ) - (rem : ℝ) / (signS : ℝ) -
          (π / 2 - (rem : ℝ) / (signS : ℝ)) = (signHalfPiS : ℝ) / (signS : ℝ) - π / 2 by ring]
        exact abs_signHalfPiS_sub_pi_div_two
      have hlip := (abs_cos_sub_cos_le _ _).trans harg
      have h1 := abs_le.mp hcos; have h2 := abs_le.mp hlip
      rw [abs_le]; rw [hS_eq] at h1 h2 ⊢; constructor <;> linarith
  have hbody : cosOnlyNat angL =
      if q == 0 then (true, vc)
      else if q == 1 then (false, vs)
      else if q == 2 then (false, vc)
      else (true, vs) := rfl
  have hcs := abs_le.mp hcos_shift
  have hvc' := abs_le.mp hvc
  have hvs' := abs_le.mp hvs
  have hadd : (366 : ℝ) / (signS : ℝ) + 3 / (signS : ℝ) = 369 / (signS : ℝ) := by ring
  rw [hbody]
  have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by clear_value q; omega
  rcases hcases with hq | hq | hq | hq
  · rw [hq] at hcs ⊢
    simp only [Nat.cast_zero, zero_mul, zero_add] at hcs
    simp only [beq_self_eq_true, ↓reduceIte, signedVal_true, abs_le]
    exact ⟨by linarith, by linarith⟩
  · rw [hq] at hcs ⊢
    have ht : Real.cos (1 * (π / 2) + (rem : ℝ) / (signS : ℝ)) =
        -Real.sin ((rem : ℝ) / (signS : ℝ)) := by
      rw [one_mul, add_comm, Real.cos_add_pi_div_two]
    simp only [Nat.cast_one, ht] at hcs
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, signedVal_false, neg_div, abs_le]
    exact ⟨by linarith, by linarith⟩
  · rw [hq] at hcs ⊢
    have ht : Real.cos (2 * (π / 2) + (rem : ℝ) / (signS : ℝ)) =
        -Real.cos ((rem : ℝ) / (signS : ℝ)) := by
      rw [show (2 : ℝ) * (π / 2) + (rem : ℝ) / (signS : ℝ) = (rem : ℝ) / (signS : ℝ) + π by ring,
        Real.cos_add_pi]
    simp only [Nat.cast_ofNat, ht] at hcs
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, signedVal_false, neg_div, abs_le]
    exact ⟨by linarith, by linarith⟩
  · rw [hq] at hcs ⊢
    have ht : Real.cos (3 * (π / 2) + (rem : ℝ) / (signS : ℝ)) =
        Real.sin ((rem : ℝ) / (signS : ℝ)) := by
      rw [show (3 : ℝ) * (π / 2) + (rem : ℝ) / (signS : ℝ) =
        ((rem : ℝ) / (signS : ℝ) + π / 2) + π by ring,
        Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]
    simp only [Nat.cast_ofNat, ht] at hcs
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, signedVal_true, abs_le]
    exact ⟨by linarith, by linarith⟩

/-- Verified simultaneous cosine and sine error bounds for `cosSinNat angL`. -/
theorem cosSinNat_bounds {angL : ℕ} (hang : angL ≤ 10 ^ 6 * signSL) :
    |signedVal (cosSinNat angL).1 (cosSinNat angL).2.1 / (signS : ℝ) -
        Real.cos ((angL : ℝ) / (signSL : ℝ))| ≤ 42 / (signS : ℝ) ∧
      |signedVal (cosSinNat angL).2.2.1 (cosSinNat angL).2.2.2 / (signS : ℝ) -
        Real.sin ((angL : ℝ) / (signSL : ℝ))| ≤ 42 / (signS : ℝ) := by
  have hred := ang_quadrant_reduction hang
  set q2 := angL / signTwoPiL
  set xS := (angL % signTwoPiL) / signSPerL
  set q := xS / signHalfPiS
  set rem := xS % signHalfPiS
  have hq3 : q ≤ 3 := hred.1
  have hrem_lt : rem < signHalfPiS := hred.2.1
  have hang_err := hred.2.2
  have hcos_shift : |Real.cos ((angL : ℝ) / (signSL : ℝ)) -
      Real.cos ((q : ℝ) * (π / 2) + (rem : ℝ) / (signS : ℝ))| ≤ 3 / (signS : ℝ) := by
    have hper : Real.cos ((q2 : ℝ) * (2 * π) + ((q : ℝ) * (π / 2) + (rem : ℝ) / (signS : ℝ))) =
        Real.cos ((q : ℝ) * (π / 2) + (rem : ℝ) / (signS : ℝ)) := by
      rw [add_comm]
      exact Real.cos_add_nat_mul_two_pi ((q : ℝ) * (π / 2) + (rem : ℝ) / (signS : ℝ)) q2
    rw [← hper]
    refine (abs_cos_sub_cos_le _ _).trans ?_
    simpa [add_assoc] using hang_err
  have hsin_shift : |Real.sin ((angL : ℝ) / (signSL : ℝ)) -
      Real.sin ((q : ℝ) * (π / 2) + (rem : ℝ) / (signS : ℝ))| ≤ 3 / (signS : ℝ) := by
    have hper : Real.sin ((q2 : ℝ) * (2 * π) + ((q : ℝ) * (π / 2) + (rem : ℝ) / (signS : ℝ))) =
        Real.sin ((q : ℝ) * (π / 2) + (rem : ℝ) / (signS : ℝ)) := by
      rw [add_comm]
      exact Real.sin_add_nat_mul_two_pi ((q : ℝ) * (π / 2) + (rem : ℝ) / (signS : ℝ)) q2
    rw [← hper]
    refine (abs_sin_sub_sin_le _ _).trans ?_
    simpa [add_assoc] using hang_err
  set c0 := if rem ≤ signQtrPiS then cosQtrDeg8 rem else sinQtrDeg7 (signHalfPiS - rem)
  set s0 := if rem ≤ signQtrPiS then sinQtrDeg7 rem else cosQtrDeg8 (signHalfPiS - rem)
  have hS_eq : (signS : ℝ) = 10 ^ 8 := by norm_num [signS_def]
  have hc0 : |(c0 : ℝ) / (signS : ℝ) - Real.cos ((rem : ℝ) / (signS : ℝ))| ≤ 39 / (signS : ℝ) := by
    simp only [c0]
    split_ifs with hle
    · exact (cosQtrDeg8_bounds hle).trans (by norm_num [signS_def])
    · have hcomp : signHalfPiS - rem ≤ signQtrPiS := by
        norm_num [signHalfPiS_def, signQtrPiS_def] at *; omega
      have hsin := sinQtrDeg7_bounds hcomp
      rw [(Real.sin_pi_div_two_sub _).symm]
      have hsub_cast : ((signHalfPiS - rem : ℕ) : ℝ) / (signS : ℝ) =
          (signHalfPiS : ℝ) / (signS : ℝ) - (rem : ℝ) / (signS : ℝ) := by
        rw [Nat.cast_sub hrem_lt.le, sub_div]
      have harg : |((signHalfPiS - rem : ℕ) : ℝ) / (signS : ℝ) -
          (π / 2 - (rem : ℝ) / (signS : ℝ))| ≤ 1 / (2 * (signS : ℝ)) := by
        rw [hsub_cast, show (signHalfPiS : ℝ) / (signS : ℝ) - (rem : ℝ) / (signS : ℝ) -
          (π / 2 - (rem : ℝ) / (signS : ℝ)) = (signHalfPiS : ℝ) / (signS : ℝ) - π / 2 by ring]
        exact abs_signHalfPiS_sub_pi_div_two
      have hlip := (abs_sin_sub_sin_le _ _).trans harg
      have h1 := abs_le.mp hsin; have h2 := abs_le.mp hlip
      rw [abs_le]; rw [hS_eq] at h1 h2 ⊢; constructor <;> linarith
  have hs0 : |(s0 : ℝ) / (signS : ℝ) - Real.sin ((rem : ℝ) / (signS : ℝ))| ≤ 39 / (signS : ℝ) := by
    simp only [s0]
    split_ifs with hle
    · exact (sinQtrDeg7_bounds hle).trans (by norm_num [signS_def])
    · have hcomp : signHalfPiS - rem ≤ signQtrPiS := by
        norm_num [signHalfPiS_def, signQtrPiS_def] at *; omega
      have hcos := cosQtrDeg8_bounds hcomp
      rw [(Real.cos_pi_div_two_sub _).symm]
      have hsub_cast : ((signHalfPiS - rem : ℕ) : ℝ) / (signS : ℝ) =
          (signHalfPiS : ℝ) / (signS : ℝ) - (rem : ℝ) / (signS : ℝ) := by
        rw [Nat.cast_sub hrem_lt.le, sub_div]
      have harg : |((signHalfPiS - rem : ℕ) : ℝ) / (signS : ℝ) -
          (π / 2 - (rem : ℝ) / (signS : ℝ))| ≤ 1 / (2 * (signS : ℝ)) := by
        rw [hsub_cast, show (signHalfPiS : ℝ) / (signS : ℝ) - (rem : ℝ) / (signS : ℝ) -
          (π / 2 - (rem : ℝ) / (signS : ℝ)) = (signHalfPiS : ℝ) / (signS : ℝ) - π / 2 by ring]
        exact abs_signHalfPiS_sub_pi_div_two
      have hlip := (abs_cos_sub_cos_le _ _).trans harg
      have h1 := abs_le.mp hcos; have h2 := abs_le.mp hlip
      rw [abs_le]; rw [hS_eq] at h1 h2 ⊢; constructor <;> linarith
  have hbody : cosSinNat angL =
      if q == 0 then (true, c0, true, s0)
      else if q == 1 then (false, s0, true, c0)
      else if q == 2 then (false, c0, false, s0)
      else (true, s0, false, c0) := rfl
  have hcs := abs_le.mp hcos_shift
  have hss := abs_le.mp hsin_shift
  have hc0' := abs_le.mp hc0
  have hs0' := abs_le.mp hs0
  have hadd : (39 : ℝ) / (signS : ℝ) + 3 / (signS : ℝ) = 42 / (signS : ℝ) := by ring
  rw [hbody]
  have hcases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by clear_value q; omega
  rcases hcases with hq | hq | hq | hq
  · rw [hq] at hcs hss ⊢
    simp only [Nat.cast_zero, zero_mul, zero_add] at hcs hss
    simp only [beq_self_eq_true, ↓reduceIte, signedVal_true, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rw [hq] at hcs hss ⊢
    have htc : Real.cos (1 * (π / 2) + (rem : ℝ) / (signS : ℝ)) =
        -Real.sin ((rem : ℝ) / (signS : ℝ)) := by
      rw [one_mul, add_comm, Real.cos_add_pi_div_two]
    have hts : Real.sin (1 * (π / 2) + (rem : ℝ) / (signS : ℝ)) =
        Real.cos ((rem : ℝ) / (signS : ℝ)) := by
      rw [one_mul, add_comm, Real.sin_add_pi_div_two]
    simp only [Nat.cast_one, htc, hts] at hcs hss
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, signedVal_false, signedVal_true,
      neg_div, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rw [hq] at hcs hss ⊢
    have htc : Real.cos (2 * (π / 2) + (rem : ℝ) / (signS : ℝ)) =
        -Real.cos ((rem : ℝ) / (signS : ℝ)) := by
      rw [show (2 : ℝ) * (π / 2) + (rem : ℝ) / (signS : ℝ) = (rem : ℝ) / (signS : ℝ) + π by ring,
        Real.cos_add_pi]
    have hts : Real.sin (2 * (π / 2) + (rem : ℝ) / (signS : ℝ)) =
        -Real.sin ((rem : ℝ) / (signS : ℝ)) := by
      rw [show (2 : ℝ) * (π / 2) + (rem : ℝ) / (signS : ℝ) = (rem : ℝ) / (signS : ℝ) + π by ring,
        Real.sin_add_pi]
    simp only [Nat.cast_ofNat, htc, hts] at hcs hss
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, signedVal_false, neg_div, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rw [hq] at hcs hss ⊢
    have htc : Real.cos (3 * (π / 2) + (rem : ℝ) / (signS : ℝ)) =
        Real.sin ((rem : ℝ) / (signS : ℝ)) := by
      rw [show (3 : ℝ) * (π / 2) + (rem : ℝ) / (signS : ℝ) =
        ((rem : ℝ) / (signS : ℝ) + π / 2) + π by ring,
        Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]
    have hts : Real.sin (3 * (π / 2) + (rem : ℝ) / (signS : ℝ)) =
        -Real.cos ((rem : ℝ) / (signS : ℝ)) := by
      rw [show (3 : ℝ) * (π / 2) + (rem : ℝ) / (signS : ℝ) =
        ((rem : ℝ) / (signS : ℝ) + π / 2) + π by ring,
        Real.sin_add_pi, Real.sin_add_pi_div_two]
    simp only [Nat.cast_ofNat, htc, hts] at hcs hss
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, signedVal_true, signedVal_false,
      neg_div, abs_le]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### 4. Validation and folding theorems for `masterTree` -/

/-- Pure kernel-reduction proof that `masterTree` stores exact entries for `k = 1..128`. -/
theorem masterTree_valid : checkTermTree masterTree 1 128 = true := rfl

private lemma eq_isqrtBits27_of_sq_bounds {k isk : ℕ}
    (h1 : isk * isk ≤ signS * signS / k) (h2 : signS * signS / k < (isk + 1) * (isk + 1)) :
    isk = isqrtBits 27 (signS * signS / k) := by
  have hlt : signS * signS / k < 4 ^ 27 :=
    (Nat.div_le_self _ _).trans_lt (by norm_num [signS_def])
  have ⟨hs1, hs2⟩ := isqrtBits_spec 27 (signS * signS / k) hlt
  simp only [sq] at hs1 hs2
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hle : (isk + 1) * (isk + 1) ≤
        isqrtBits 27 (signS * signS / k) * isqrtBits 27 (signS * signS / k) :=
      Nat.mul_le_mul h h
    omega
  · have hle : (isqrtBits 27 (signS * signS / k) + 1) *
        (isqrtBits 27 (signS * signS / k) + 1) ≤ isk * isk :=
      Nat.mul_le_mul h h
    omega

private lemma treeFold2_spec (t : TermTree) (a b N : ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) (hval : checkTermTree t a b = true) :
    let g := fun k ↦ f k (k * k) (logRatNat k 1) (isqrtBits 27 (signS * signS / k))
    treeFold2 N f t =
      (∑ k ∈ Finset.Icc a (min b N), (g k).1, ∑ k ∈ Finset.Icc a (min b N), (g k).2) := by
  induction t generalizing a b with
  | leaf k k2 lk isk =>
    intro g
    simp only [checkTermTree, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hsq1⟩, hsq2⟩ := hval
    have hisk : isk = isqrtBits 27 (signS * signS / k) :=
      eq_isqrtBits27_of_sq_bounds hsq1 hsq2
    subst hisk
    simp only [treeFold2]
    split_ifs with hle
    · rw [min_eq_left hle, Finset.Icc_self]; simp [g]
    · rw [min_eq_right (by omega), Finset.Icc_eq_empty (by omega)]; simp
  | node lo hi l r ihl ihr =>
    intro g
    simp only [checkTermTree, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hab⟩, hl⟩, hr⟩ := hval
    set m := (lo + hi) / 2
    simp only [treeFold2]
    split_ifs with hlt
    · rw [min_eq_right (by omega), Finset.Icc_eq_empty (by omega)]; simp
    · rw [ihl lo m hl, ihr (m + 1) hi hr]
      dsimp only
      have hsplit : Finset.Icc lo (min hi N) =
          Finset.Icc lo (min m N) ∪ Finset.Icc (m + 1) (min hi N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc lo (min m N)) (Finset.Icc (m + 1) (min hi N)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj]

private lemma treeFold4_spec (t : TermTree) (a b N : ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) (hval : checkTermTree t a b = true) :
    let g := fun k ↦ f k (k * k) (logRatNat k 1) (isqrtBits 27 (signS * signS / k))
    treeFold4 N f t =
      (∑ k ∈ Finset.Icc a (min b N), (g k).1,
       ∑ k ∈ Finset.Icc a (min b N), (g k).2.1,
       ∑ k ∈ Finset.Icc a (min b N), (g k).2.2.1,
       ∑ k ∈ Finset.Icc a (min b N), (g k).2.2.2) := by
  induction t generalizing a b with
  | leaf k k2 lk isk =>
    intro g
    simp only [checkTermTree, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hsq1⟩, hsq2⟩ := hval
    have hisk : isk = isqrtBits 27 (signS * signS / k) :=
      eq_isqrtBits27_of_sq_bounds hsq1 hsq2
    subst hisk
    simp only [treeFold4]
    split_ifs with hle
    · rw [min_eq_left hle, Finset.Icc_self]; simp [g]
    · rw [min_eq_right (by omega), Finset.Icc_eq_empty (by omega)]; simp
  | node lo hi l r ihl ihr =>
    intro g
    simp only [checkTermTree, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hab⟩, hl⟩, hr⟩ := hval
    set m := (lo + hi) / 2
    simp only [treeFold4]
    split_ifs with hlt
    · rw [min_eq_right (by omega), Finset.Icc_eq_empty (by omega)]; simp
    · rw [ihl lo m hl, ihr (m + 1) hi hr]
      dsimp only
      have hsplit : Finset.Icc lo (min hi N) =
          Finset.Icc lo (min m N) ∪ Finset.Icc (m + 1) (min hi N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc lo (min m N)) (Finset.Icc (m + 1) (min hi N)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj,
        Finset.sum_union hdisj, Finset.sum_union hdisj]

private lemma treeLookup_spec (t : TermTree) (a b k : ℕ)
    (hval : checkTermTree t a b = true) (hka : a ≤ k) (hkb : k ≤ b) :
    treeLookup k t = (k, k * k, logRatNat k 1, isqrtBits 27 (signS * signS / k)) := by
  induction t generalizing a b with
  | leaf k' k2 lk isk =>
    simp only [checkTermTree, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hsq1⟩, hsq2⟩ := hval
    have hisk : isk = isqrtBits 27 (signS * signS / k') :=
      eq_isqrtBits27_of_sq_bounds hsq1 hsq2
    subst hisk
    have hk : k' = k := by omega
    subst hk; rfl
  | node lo hi l r ihl ihr =>
    simp only [checkTermTree, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hab⟩, hl⟩, hr⟩ := hval
    simp only [treeLookup]
    split_ifs with hle
    · exact ihl lo ((lo + hi) / 2) hl hka hle
    · exact ihr ((lo + hi) / 2 + 1) hi hr (by omega) hkb

private lemma sum_Icc_one_eq_sum_range (N : ℕ) (h : ℕ → ℕ) :
    ∑ k ∈ Finset.Icc 1 N, h k = ∑ n ∈ Finset.range N, h (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    omega

/-- Folding a `(pos, neg)` evaluator over `masterTree` up to `N ≤ 128` equals the exact
`Finset.range N` sum over `k = n + 1`. -/
theorem treeFold2_masterTree {N : ℕ} (hN : N ≤ 128) (f : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) :
    let g := fun k ↦ f k (k * k) (logRatNat k 1) (isqrtBits 27 (signS * signS / k))
    treeFold2 N f masterTree =
      (∑ n ∈ Finset.range N, (g (n + 1)).1, ∑ n ∈ Finset.range N, (g (n + 1)).2) := by
  intro g
  have h := treeFold2_spec masterTree 1 128 N f masterTree_valid
  rw [min_eq_right hN] at h
  rw [h, sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range]

/-- Folding a 4-tuple evaluator over `masterTree` up to `N ≤ 128` equals the exact
`Finset.range N` sum over `k = n + 1`. -/
theorem treeFold4_masterTree {N : ℕ} (hN : N ≤ 128) (f : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ) :
    let g := fun k ↦ f k (k * k) (logRatNat k 1) (isqrtBits 27 (signS * signS / k))
    treeFold4 N f masterTree =
      (∑ n ∈ Finset.range N, (g (n + 1)).1,
       ∑ n ∈ Finset.range N, (g (n + 1)).2.1,
       ∑ n ∈ Finset.range N, (g (n + 1)).2.2.1,
       ∑ n ∈ Finset.range N, (g (n + 1)).2.2.2) := by
  intro g
  have h := treeFold4_spec masterTree 1 128 N f masterTree_valid
  rw [min_eq_right hN] at h
  rw [h, sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range,
    sum_Icc_one_eq_sum_range, sum_Icc_one_eq_sum_range]

/-- Looking up `1 ≤ k ≤ 128` in `masterTree` returns the exact precomputed entry for `k`. -/
theorem treeLookup_masterTree {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 128) :
    treeLookup k masterTree =
      (k, k * k, logRatNat k 1, isqrtBits 27 (signS * signS / k)) :=
  treeLookup_spec masterTree 1 128 k masterTree_valid hk1 hk2

end

end ExplicitPrimeAbundancy
