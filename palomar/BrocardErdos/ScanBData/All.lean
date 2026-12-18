module

public import BrocardErdos.ScanB
public import BrocardErdos.ScanBData.Part00
public import BrocardErdos.ScanBData.Part01
public import BrocardErdos.ScanBData.Part02
public import BrocardErdos.ScanBData.Part03
public import BrocardErdos.ScanBData.Part04
public import BrocardErdos.ScanBData.Part05
public import BrocardErdos.ScanBData.Part06
public import BrocardErdos.ScanBData.Part07
public import BrocardErdos.ScanBData.Part08
public import BrocardErdos.ScanBData.Part09
public import BrocardErdos.ScanBData.Part10
public import BrocardErdos.ScanBData.Part11
public import BrocardErdos.ScanBData.Part12
public import BrocardErdos.ScanBData.Part13
public import BrocardErdos.ScanBData.Part14
public import BrocardErdos.ScanBData.Part15
public import BrocardErdos.ScanBData.Part16
public import BrocardErdos.ScanBData.Part17
public import BrocardErdos.ScanBData.Part18
public import BrocardErdos.ScanBData.Part19
public import BrocardErdos.ScanBData.Part20
public import BrocardErdos.ScanBData.Part21
public import BrocardErdos.ScanBData.Part22
public import BrocardErdos.ScanBData.Part23
public import BrocardErdos.ScanBData.Part24
public import BrocardErdos.ScanBData.Part25
public import BrocardErdos.ScanBData.Part26
public import BrocardErdos.ScanBData.Part27
public import BrocardErdos.ScanBData.Part28
public import BrocardErdos.ScanBData.Part29
public import BrocardErdos.ScanBData.Part30
public import BrocardErdos.ScanBData.Part31
public import BrocardErdos.ScanBData.Part32
public import BrocardErdos.ScanBData.Part33
public import BrocardErdos.ScanBData.Part34
public import BrocardErdos.ScanBData.Part35
public import BrocardErdos.ScanBData.Part36
public import BrocardErdos.ScanBData.Part37
public import BrocardErdos.ScanBData.Part38
public import BrocardErdos.ScanBData.Part39

@[expose] public section

namespace ScanB

theorem base : 40320 = (8 : ℕ).factorial % M := by decide +kernel

theorem finite : ∀ i, 8 ≤ i → i < 1000000 → ∀ x, i.factorial ≠ x * (x + 1) := by
  have s00 := step (n' := 25008) part00 base (by norm_num)
  have s01 := step (n' := 50008) part01 s00.1 (by norm_num)
  have s02 := step (n' := 75008) part02 s01.1 (by norm_num)
  have s03 := step (n' := 100008) part03 s02.1 (by norm_num)
  have s04 := step (n' := 125008) part04 s03.1 (by norm_num)
  have s05 := step (n' := 150008) part05 s04.1 (by norm_num)
  have s06 := step (n' := 175008) part06 s05.1 (by norm_num)
  have s07 := step (n' := 200008) part07 s06.1 (by norm_num)
  have s08 := step (n' := 225008) part08 s07.1 (by norm_num)
  have s09 := step (n' := 250008) part09 s08.1 (by norm_num)
  have s10 := step (n' := 275008) part10 s09.1 (by norm_num)
  have s11 := step (n' := 300008) part11 s10.1 (by norm_num)
  have s12 := step (n' := 325008) part12 s11.1 (by norm_num)
  have s13 := step (n' := 350008) part13 s12.1 (by norm_num)
  have s14 := step (n' := 375008) part14 s13.1 (by norm_num)
  have s15 := step (n' := 400008) part15 s14.1 (by norm_num)
  have s16 := step (n' := 425008) part16 s15.1 (by norm_num)
  have s17 := step (n' := 450008) part17 s16.1 (by norm_num)
  have s18 := step (n' := 475008) part18 s17.1 (by norm_num)
  have s19 := step (n' := 500008) part19 s18.1 (by norm_num)
  have s20 := step (n' := 525008) part20 s19.1 (by norm_num)
  have s21 := step (n' := 550008) part21 s20.1 (by norm_num)
  have s22 := step (n' := 575008) part22 s21.1 (by norm_num)
  have s23 := step (n' := 600008) part23 s22.1 (by norm_num)
  have s24 := step (n' := 625008) part24 s23.1 (by norm_num)
  have s25 := step (n' := 650008) part25 s24.1 (by norm_num)
  have s26 := step (n' := 675008) part26 s25.1 (by norm_num)
  have s27 := step (n' := 700008) part27 s26.1 (by norm_num)
  have s28 := step (n' := 725008) part28 s27.1 (by norm_num)
  have s29 := step (n' := 750008) part29 s28.1 (by norm_num)
  have s30 := step (n' := 775008) part30 s29.1 (by norm_num)
  have s31 := step (n' := 800008) part31 s30.1 (by norm_num)
  have s32 := step (n' := 825008) part32 s31.1 (by norm_num)
  have s33 := step (n' := 850008) part33 s32.1 (by norm_num)
  have s34 := step (n' := 875008) part34 s33.1 (by norm_num)
  have s35 := step (n' := 900008) part35 s34.1 (by norm_num)
  have s36 := step (n' := 925008) part36 s35.1 (by norm_num)
  have s37 := step (n' := 950008) part37 s36.1 (by norm_num)
  have s38 := step (n' := 975008) part38 s37.1 (by norm_num)
  have s39 := step (n' := 1000000) part39 s38.1 (by norm_num)
  intro i h1 h2
  rcases Nat.lt_or_ge i 25008 with h | h00
  · exact s00.2 i (h1) h
  rcases Nat.lt_or_ge i 50008 with h | h01
  · exact s01.2 i (h00) h
  rcases Nat.lt_or_ge i 75008 with h | h02
  · exact s02.2 i (h01) h
  rcases Nat.lt_or_ge i 100008 with h | h03
  · exact s03.2 i (h02) h
  rcases Nat.lt_or_ge i 125008 with h | h04
  · exact s04.2 i (h03) h
  rcases Nat.lt_or_ge i 150008 with h | h05
  · exact s05.2 i (h04) h
  rcases Nat.lt_or_ge i 175008 with h | h06
  · exact s06.2 i (h05) h
  rcases Nat.lt_or_ge i 200008 with h | h07
  · exact s07.2 i (h06) h
  rcases Nat.lt_or_ge i 225008 with h | h08
  · exact s08.2 i (h07) h
  rcases Nat.lt_or_ge i 250008 with h | h09
  · exact s09.2 i (h08) h
  rcases Nat.lt_or_ge i 275008 with h | h10
  · exact s10.2 i (h09) h
  rcases Nat.lt_or_ge i 300008 with h | h11
  · exact s11.2 i (h10) h
  rcases Nat.lt_or_ge i 325008 with h | h12
  · exact s12.2 i (h11) h
  rcases Nat.lt_or_ge i 350008 with h | h13
  · exact s13.2 i (h12) h
  rcases Nat.lt_or_ge i 375008 with h | h14
  · exact s14.2 i (h13) h
  rcases Nat.lt_or_ge i 400008 with h | h15
  · exact s15.2 i (h14) h
  rcases Nat.lt_or_ge i 425008 with h | h16
  · exact s16.2 i (h15) h
  rcases Nat.lt_or_ge i 450008 with h | h17
  · exact s17.2 i (h16) h
  rcases Nat.lt_or_ge i 475008 with h | h18
  · exact s18.2 i (h17) h
  rcases Nat.lt_or_ge i 500008 with h | h19
  · exact s19.2 i (h18) h
  rcases Nat.lt_or_ge i 525008 with h | h20
  · exact s20.2 i (h19) h
  rcases Nat.lt_or_ge i 550008 with h | h21
  · exact s21.2 i (h20) h
  rcases Nat.lt_or_ge i 575008 with h | h22
  · exact s22.2 i (h21) h
  rcases Nat.lt_or_ge i 600008 with h | h23
  · exact s23.2 i (h22) h
  rcases Nat.lt_or_ge i 625008 with h | h24
  · exact s24.2 i (h23) h
  rcases Nat.lt_or_ge i 650008 with h | h25
  · exact s25.2 i (h24) h
  rcases Nat.lt_or_ge i 675008 with h | h26
  · exact s26.2 i (h25) h
  rcases Nat.lt_or_ge i 700008 with h | h27
  · exact s27.2 i (h26) h
  rcases Nat.lt_or_ge i 725008 with h | h28
  · exact s28.2 i (h27) h
  rcases Nat.lt_or_ge i 750008 with h | h29
  · exact s29.2 i (h28) h
  rcases Nat.lt_or_ge i 775008 with h | h30
  · exact s30.2 i (h29) h
  rcases Nat.lt_or_ge i 800008 with h | h31
  · exact s31.2 i (h30) h
  rcases Nat.lt_or_ge i 825008 with h | h32
  · exact s32.2 i (h31) h
  rcases Nat.lt_or_ge i 850008 with h | h33
  · exact s33.2 i (h32) h
  rcases Nat.lt_or_ge i 875008 with h | h34
  · exact s34.2 i (h33) h
  rcases Nat.lt_or_ge i 900008 with h | h35
  · exact s35.2 i (h34) h
  rcases Nat.lt_or_ge i 925008 with h | h36
  · exact s36.2 i (h35) h
  rcases Nat.lt_or_ge i 950008 with h | h37
  · exact s37.2 i (h36) h
  rcases Nat.lt_or_ge i 975008 with h | h38
  · exact s38.2 i (h37) h
  exact s39.2 i (h38) h2

end ScanB
