module

public import BrocardErdos.ScanA
public import BrocardErdos.ScanAData.Part00
public import BrocardErdos.ScanAData.Part01
public import BrocardErdos.ScanAData.Part02
public import BrocardErdos.ScanAData.Part03
public import BrocardErdos.ScanAData.Part04
public import BrocardErdos.ScanAData.Part05
public import BrocardErdos.ScanAData.Part06
public import BrocardErdos.ScanAData.Part07
public import BrocardErdos.ScanAData.Part08
public import BrocardErdos.ScanAData.Part09
public import BrocardErdos.ScanAData.Part10
public import BrocardErdos.ScanAData.Part11
public import BrocardErdos.ScanAData.Part12
public import BrocardErdos.ScanAData.Part13
public import BrocardErdos.ScanAData.Part14
public import BrocardErdos.ScanAData.Part15
public import BrocardErdos.ScanAData.Part16
public import BrocardErdos.ScanAData.Part17
public import BrocardErdos.ScanAData.Part18
public import BrocardErdos.ScanAData.Part19
public import BrocardErdos.ScanAData.Part20
public import BrocardErdos.ScanAData.Part21
public import BrocardErdos.ScanAData.Part22
public import BrocardErdos.ScanAData.Part23
public import BrocardErdos.ScanAData.Part24
public import BrocardErdos.ScanAData.Part25
public import BrocardErdos.ScanAData.Part26
public import BrocardErdos.ScanAData.Part27
public import BrocardErdos.ScanAData.Part28
public import BrocardErdos.ScanAData.Part29
public import BrocardErdos.ScanAData.Part30
public import BrocardErdos.ScanAData.Part31
public import BrocardErdos.ScanAData.Part32
public import BrocardErdos.ScanAData.Part33
public import BrocardErdos.ScanAData.Part34
public import BrocardErdos.ScanAData.Part35
public import BrocardErdos.ScanAData.Part36
public import BrocardErdos.ScanAData.Part37
public import BrocardErdos.ScanAData.Part38
public import BrocardErdos.ScanAData.Part39
public import BrocardErdos.ScanAData.Part40
public import BrocardErdos.ScanAData.Part41
public import BrocardErdos.ScanAData.Part42
public import BrocardErdos.ScanAData.Part43
public import BrocardErdos.ScanAData.Part44
public import BrocardErdos.ScanAData.Part45
public import BrocardErdos.ScanAData.Part46
public import BrocardErdos.ScanAData.Part47
public import BrocardErdos.ScanAData.Part48
public import BrocardErdos.ScanAData.Part49
public import BrocardErdos.ScanAData.Part50
public import BrocardErdos.ScanAData.Part51
public import BrocardErdos.ScanAData.Part52
public import BrocardErdos.ScanAData.Part53
public import BrocardErdos.ScanAData.Part54
public import BrocardErdos.ScanAData.Part55
public import BrocardErdos.ScanAData.Part56
public import BrocardErdos.ScanAData.Part57
public import BrocardErdos.ScanAData.Part58
public import BrocardErdos.ScanAData.Part59
public import BrocardErdos.ScanAData.Part60
public import BrocardErdos.ScanAData.Part61
public import BrocardErdos.ScanAData.Part62
public import BrocardErdos.ScanAData.Part63
public import BrocardErdos.ScanAData.Part64
public import BrocardErdos.ScanAData.Part65
public import BrocardErdos.ScanAData.Part66
public import BrocardErdos.ScanAData.Part67
public import BrocardErdos.ScanAData.Part68
public import BrocardErdos.ScanAData.Part69
public import BrocardErdos.ScanAData.Part70
public import BrocardErdos.ScanAData.Part71
public import BrocardErdos.ScanAData.Part72
public import BrocardErdos.ScanAData.Part73
public import BrocardErdos.ScanAData.Part74
public import BrocardErdos.ScanAData.Part75
public import BrocardErdos.ScanAData.Part76
public import BrocardErdos.ScanAData.Part77
public import BrocardErdos.ScanAData.Part78
public import BrocardErdos.ScanAData.Part79
public import BrocardErdos.ScanAData.Part80
public import BrocardErdos.ScanAData.Part81
public import BrocardErdos.ScanAData.Part82
public import BrocardErdos.ScanAData.Part83
public import BrocardErdos.ScanAData.Part84
public import BrocardErdos.ScanAData.Part85
public import BrocardErdos.ScanAData.Part86
public import BrocardErdos.ScanAData.Part87
public import BrocardErdos.ScanAData.Part88
public import BrocardErdos.ScanAData.Part89
public import BrocardErdos.ScanAData.Part90
public import BrocardErdos.ScanAData.Part91
public import BrocardErdos.ScanAData.Part92
public import BrocardErdos.ScanAData.Part93
public import BrocardErdos.ScanAData.Part94
public import BrocardErdos.ScanAData.Part95
public import BrocardErdos.ScanAData.Part96
public import BrocardErdos.ScanAData.Part97
public import BrocardErdos.ScanAData.Part98
public import BrocardErdos.ScanAData.Part99

@[expose] public section

namespace ScanA

theorem base : 40320 = (8 : ℕ).factorial % M := by decide +kernel

theorem finite : ∀ i, 8 ≤ i → i < 1000000 → ∀ m, i.factorial + 1 ≠ m ^ 2 := by
  have s00 := step (n' := 10008) part00 base (by norm_num)
  have s01 := step (n' := 20008) part01 s00.1 (by norm_num)
  have s02 := step (n' := 30008) part02 s01.1 (by norm_num)
  have s03 := step (n' := 40008) part03 s02.1 (by norm_num)
  have s04 := step (n' := 50008) part04 s03.1 (by norm_num)
  have s05 := step (n' := 60008) part05 s04.1 (by norm_num)
  have s06 := step (n' := 70008) part06 s05.1 (by norm_num)
  have s07 := step (n' := 80008) part07 s06.1 (by norm_num)
  have s08 := step (n' := 90008) part08 s07.1 (by norm_num)
  have s09 := step (n' := 100008) part09 s08.1 (by norm_num)
  have s10 := step (n' := 110008) part10 s09.1 (by norm_num)
  have s11 := step (n' := 120008) part11 s10.1 (by norm_num)
  have s12 := step (n' := 130008) part12 s11.1 (by norm_num)
  have s13 := step (n' := 140008) part13 s12.1 (by norm_num)
  have s14 := step (n' := 150008) part14 s13.1 (by norm_num)
  have s15 := step (n' := 160008) part15 s14.1 (by norm_num)
  have s16 := step (n' := 170008) part16 s15.1 (by norm_num)
  have s17 := step (n' := 180008) part17 s16.1 (by norm_num)
  have s18 := step (n' := 190008) part18 s17.1 (by norm_num)
  have s19 := step (n' := 200008) part19 s18.1 (by norm_num)
  have s20 := step (n' := 210008) part20 s19.1 (by norm_num)
  have s21 := step (n' := 220008) part21 s20.1 (by norm_num)
  have s22 := step (n' := 230008) part22 s21.1 (by norm_num)
  have s23 := step (n' := 240008) part23 s22.1 (by norm_num)
  have s24 := step (n' := 250008) part24 s23.1 (by norm_num)
  have s25 := step (n' := 260008) part25 s24.1 (by norm_num)
  have s26 := step (n' := 270008) part26 s25.1 (by norm_num)
  have s27 := step (n' := 280008) part27 s26.1 (by norm_num)
  have s28 := step (n' := 290008) part28 s27.1 (by norm_num)
  have s29 := step (n' := 300008) part29 s28.1 (by norm_num)
  have s30 := step (n' := 310008) part30 s29.1 (by norm_num)
  have s31 := step (n' := 320008) part31 s30.1 (by norm_num)
  have s32 := step (n' := 330008) part32 s31.1 (by norm_num)
  have s33 := step (n' := 340008) part33 s32.1 (by norm_num)
  have s34 := step (n' := 350008) part34 s33.1 (by norm_num)
  have s35 := step (n' := 360008) part35 s34.1 (by norm_num)
  have s36 := step (n' := 370008) part36 s35.1 (by norm_num)
  have s37 := step (n' := 380008) part37 s36.1 (by norm_num)
  have s38 := step (n' := 390008) part38 s37.1 (by norm_num)
  have s39 := step (n' := 400008) part39 s38.1 (by norm_num)
  have s40 := step (n' := 410008) part40 s39.1 (by norm_num)
  have s41 := step (n' := 420008) part41 s40.1 (by norm_num)
  have s42 := step (n' := 430008) part42 s41.1 (by norm_num)
  have s43 := step (n' := 440008) part43 s42.1 (by norm_num)
  have s44 := step (n' := 450008) part44 s43.1 (by norm_num)
  have s45 := step (n' := 460008) part45 s44.1 (by norm_num)
  have s46 := step (n' := 470008) part46 s45.1 (by norm_num)
  have s47 := step (n' := 480008) part47 s46.1 (by norm_num)
  have s48 := step (n' := 490008) part48 s47.1 (by norm_num)
  have s49 := step (n' := 500008) part49 s48.1 (by norm_num)
  have s50 := step (n' := 510008) part50 s49.1 (by norm_num)
  have s51 := step (n' := 520008) part51 s50.1 (by norm_num)
  have s52 := step (n' := 530008) part52 s51.1 (by norm_num)
  have s53 := step (n' := 540008) part53 s52.1 (by norm_num)
  have s54 := step (n' := 550008) part54 s53.1 (by norm_num)
  have s55 := step (n' := 560008) part55 s54.1 (by norm_num)
  have s56 := step (n' := 570008) part56 s55.1 (by norm_num)
  have s57 := step (n' := 580008) part57 s56.1 (by norm_num)
  have s58 := step (n' := 590008) part58 s57.1 (by norm_num)
  have s59 := step (n' := 600008) part59 s58.1 (by norm_num)
  have s60 := step (n' := 610008) part60 s59.1 (by norm_num)
  have s61 := step (n' := 620008) part61 s60.1 (by norm_num)
  have s62 := step (n' := 630008) part62 s61.1 (by norm_num)
  have s63 := step (n' := 640008) part63 s62.1 (by norm_num)
  have s64 := step (n' := 650008) part64 s63.1 (by norm_num)
  have s65 := step (n' := 660008) part65 s64.1 (by norm_num)
  have s66 := step (n' := 670008) part66 s65.1 (by norm_num)
  have s67 := step (n' := 680008) part67 s66.1 (by norm_num)
  have s68 := step (n' := 690008) part68 s67.1 (by norm_num)
  have s69 := step (n' := 700008) part69 s68.1 (by norm_num)
  have s70 := step (n' := 710008) part70 s69.1 (by norm_num)
  have s71 := step (n' := 720008) part71 s70.1 (by norm_num)
  have s72 := step (n' := 730008) part72 s71.1 (by norm_num)
  have s73 := step (n' := 740008) part73 s72.1 (by norm_num)
  have s74 := step (n' := 750008) part74 s73.1 (by norm_num)
  have s75 := step (n' := 760008) part75 s74.1 (by norm_num)
  have s76 := step (n' := 770008) part76 s75.1 (by norm_num)
  have s77 := step (n' := 780008) part77 s76.1 (by norm_num)
  have s78 := step (n' := 790008) part78 s77.1 (by norm_num)
  have s79 := step (n' := 800008) part79 s78.1 (by norm_num)
  have s80 := step (n' := 810008) part80 s79.1 (by norm_num)
  have s81 := step (n' := 820008) part81 s80.1 (by norm_num)
  have s82 := step (n' := 830008) part82 s81.1 (by norm_num)
  have s83 := step (n' := 840008) part83 s82.1 (by norm_num)
  have s84 := step (n' := 850008) part84 s83.1 (by norm_num)
  have s85 := step (n' := 860008) part85 s84.1 (by norm_num)
  have s86 := step (n' := 870008) part86 s85.1 (by norm_num)
  have s87 := step (n' := 880008) part87 s86.1 (by norm_num)
  have s88 := step (n' := 890008) part88 s87.1 (by norm_num)
  have s89 := step (n' := 900008) part89 s88.1 (by norm_num)
  have s90 := step (n' := 910008) part90 s89.1 (by norm_num)
  have s91 := step (n' := 920008) part91 s90.1 (by norm_num)
  have s92 := step (n' := 930008) part92 s91.1 (by norm_num)
  have s93 := step (n' := 940008) part93 s92.1 (by norm_num)
  have s94 := step (n' := 950008) part94 s93.1 (by norm_num)
  have s95 := step (n' := 960008) part95 s94.1 (by norm_num)
  have s96 := step (n' := 970008) part96 s95.1 (by norm_num)
  have s97 := step (n' := 980008) part97 s96.1 (by norm_num)
  have s98 := step (n' := 990008) part98 s97.1 (by norm_num)
  have s99 := step (n' := 1000000) part99 s98.1 (by norm_num)
  intro i h1 h2
  rcases Nat.lt_or_ge i 10008 with h | h00
  · exact s00.2 i (h1) h
  rcases Nat.lt_or_ge i 20008 with h | h01
  · exact s01.2 i (h00) h
  rcases Nat.lt_or_ge i 30008 with h | h02
  · exact s02.2 i (h01) h
  rcases Nat.lt_or_ge i 40008 with h | h03
  · exact s03.2 i (h02) h
  rcases Nat.lt_or_ge i 50008 with h | h04
  · exact s04.2 i (h03) h
  rcases Nat.lt_or_ge i 60008 with h | h05
  · exact s05.2 i (h04) h
  rcases Nat.lt_or_ge i 70008 with h | h06
  · exact s06.2 i (h05) h
  rcases Nat.lt_or_ge i 80008 with h | h07
  · exact s07.2 i (h06) h
  rcases Nat.lt_or_ge i 90008 with h | h08
  · exact s08.2 i (h07) h
  rcases Nat.lt_or_ge i 100008 with h | h09
  · exact s09.2 i (h08) h
  rcases Nat.lt_or_ge i 110008 with h | h10
  · exact s10.2 i (h09) h
  rcases Nat.lt_or_ge i 120008 with h | h11
  · exact s11.2 i (h10) h
  rcases Nat.lt_or_ge i 130008 with h | h12
  · exact s12.2 i (h11) h
  rcases Nat.lt_or_ge i 140008 with h | h13
  · exact s13.2 i (h12) h
  rcases Nat.lt_or_ge i 150008 with h | h14
  · exact s14.2 i (h13) h
  rcases Nat.lt_or_ge i 160008 with h | h15
  · exact s15.2 i (h14) h
  rcases Nat.lt_or_ge i 170008 with h | h16
  · exact s16.2 i (h15) h
  rcases Nat.lt_or_ge i 180008 with h | h17
  · exact s17.2 i (h16) h
  rcases Nat.lt_or_ge i 190008 with h | h18
  · exact s18.2 i (h17) h
  rcases Nat.lt_or_ge i 200008 with h | h19
  · exact s19.2 i (h18) h
  rcases Nat.lt_or_ge i 210008 with h | h20
  · exact s20.2 i (h19) h
  rcases Nat.lt_or_ge i 220008 with h | h21
  · exact s21.2 i (h20) h
  rcases Nat.lt_or_ge i 230008 with h | h22
  · exact s22.2 i (h21) h
  rcases Nat.lt_or_ge i 240008 with h | h23
  · exact s23.2 i (h22) h
  rcases Nat.lt_or_ge i 250008 with h | h24
  · exact s24.2 i (h23) h
  rcases Nat.lt_or_ge i 260008 with h | h25
  · exact s25.2 i (h24) h
  rcases Nat.lt_or_ge i 270008 with h | h26
  · exact s26.2 i (h25) h
  rcases Nat.lt_or_ge i 280008 with h | h27
  · exact s27.2 i (h26) h
  rcases Nat.lt_or_ge i 290008 with h | h28
  · exact s28.2 i (h27) h
  rcases Nat.lt_or_ge i 300008 with h | h29
  · exact s29.2 i (h28) h
  rcases Nat.lt_or_ge i 310008 with h | h30
  · exact s30.2 i (h29) h
  rcases Nat.lt_or_ge i 320008 with h | h31
  · exact s31.2 i (h30) h
  rcases Nat.lt_or_ge i 330008 with h | h32
  · exact s32.2 i (h31) h
  rcases Nat.lt_or_ge i 340008 with h | h33
  · exact s33.2 i (h32) h
  rcases Nat.lt_or_ge i 350008 with h | h34
  · exact s34.2 i (h33) h
  rcases Nat.lt_or_ge i 360008 with h | h35
  · exact s35.2 i (h34) h
  rcases Nat.lt_or_ge i 370008 with h | h36
  · exact s36.2 i (h35) h
  rcases Nat.lt_or_ge i 380008 with h | h37
  · exact s37.2 i (h36) h
  rcases Nat.lt_or_ge i 390008 with h | h38
  · exact s38.2 i (h37) h
  rcases Nat.lt_or_ge i 400008 with h | h39
  · exact s39.2 i (h38) h
  rcases Nat.lt_or_ge i 410008 with h | h40
  · exact s40.2 i (h39) h
  rcases Nat.lt_or_ge i 420008 with h | h41
  · exact s41.2 i (h40) h
  rcases Nat.lt_or_ge i 430008 with h | h42
  · exact s42.2 i (h41) h
  rcases Nat.lt_or_ge i 440008 with h | h43
  · exact s43.2 i (h42) h
  rcases Nat.lt_or_ge i 450008 with h | h44
  · exact s44.2 i (h43) h
  rcases Nat.lt_or_ge i 460008 with h | h45
  · exact s45.2 i (h44) h
  rcases Nat.lt_or_ge i 470008 with h | h46
  · exact s46.2 i (h45) h
  rcases Nat.lt_or_ge i 480008 with h | h47
  · exact s47.2 i (h46) h
  rcases Nat.lt_or_ge i 490008 with h | h48
  · exact s48.2 i (h47) h
  rcases Nat.lt_or_ge i 500008 with h | h49
  · exact s49.2 i (h48) h
  rcases Nat.lt_or_ge i 510008 with h | h50
  · exact s50.2 i (h49) h
  rcases Nat.lt_or_ge i 520008 with h | h51
  · exact s51.2 i (h50) h
  rcases Nat.lt_or_ge i 530008 with h | h52
  · exact s52.2 i (h51) h
  rcases Nat.lt_or_ge i 540008 with h | h53
  · exact s53.2 i (h52) h
  rcases Nat.lt_or_ge i 550008 with h | h54
  · exact s54.2 i (h53) h
  rcases Nat.lt_or_ge i 560008 with h | h55
  · exact s55.2 i (h54) h
  rcases Nat.lt_or_ge i 570008 with h | h56
  · exact s56.2 i (h55) h
  rcases Nat.lt_or_ge i 580008 with h | h57
  · exact s57.2 i (h56) h
  rcases Nat.lt_or_ge i 590008 with h | h58
  · exact s58.2 i (h57) h
  rcases Nat.lt_or_ge i 600008 with h | h59
  · exact s59.2 i (h58) h
  rcases Nat.lt_or_ge i 610008 with h | h60
  · exact s60.2 i (h59) h
  rcases Nat.lt_or_ge i 620008 with h | h61
  · exact s61.2 i (h60) h
  rcases Nat.lt_or_ge i 630008 with h | h62
  · exact s62.2 i (h61) h
  rcases Nat.lt_or_ge i 640008 with h | h63
  · exact s63.2 i (h62) h
  rcases Nat.lt_or_ge i 650008 with h | h64
  · exact s64.2 i (h63) h
  rcases Nat.lt_or_ge i 660008 with h | h65
  · exact s65.2 i (h64) h
  rcases Nat.lt_or_ge i 670008 with h | h66
  · exact s66.2 i (h65) h
  rcases Nat.lt_or_ge i 680008 with h | h67
  · exact s67.2 i (h66) h
  rcases Nat.lt_or_ge i 690008 with h | h68
  · exact s68.2 i (h67) h
  rcases Nat.lt_or_ge i 700008 with h | h69
  · exact s69.2 i (h68) h
  rcases Nat.lt_or_ge i 710008 with h | h70
  · exact s70.2 i (h69) h
  rcases Nat.lt_or_ge i 720008 with h | h71
  · exact s71.2 i (h70) h
  rcases Nat.lt_or_ge i 730008 with h | h72
  · exact s72.2 i (h71) h
  rcases Nat.lt_or_ge i 740008 with h | h73
  · exact s73.2 i (h72) h
  rcases Nat.lt_or_ge i 750008 with h | h74
  · exact s74.2 i (h73) h
  rcases Nat.lt_or_ge i 760008 with h | h75
  · exact s75.2 i (h74) h
  rcases Nat.lt_or_ge i 770008 with h | h76
  · exact s76.2 i (h75) h
  rcases Nat.lt_or_ge i 780008 with h | h77
  · exact s77.2 i (h76) h
  rcases Nat.lt_or_ge i 790008 with h | h78
  · exact s78.2 i (h77) h
  rcases Nat.lt_or_ge i 800008 with h | h79
  · exact s79.2 i (h78) h
  rcases Nat.lt_or_ge i 810008 with h | h80
  · exact s80.2 i (h79) h
  rcases Nat.lt_or_ge i 820008 with h | h81
  · exact s81.2 i (h80) h
  rcases Nat.lt_or_ge i 830008 with h | h82
  · exact s82.2 i (h81) h
  rcases Nat.lt_or_ge i 840008 with h | h83
  · exact s83.2 i (h82) h
  rcases Nat.lt_or_ge i 850008 with h | h84
  · exact s84.2 i (h83) h
  rcases Nat.lt_or_ge i 860008 with h | h85
  · exact s85.2 i (h84) h
  rcases Nat.lt_or_ge i 870008 with h | h86
  · exact s86.2 i (h85) h
  rcases Nat.lt_or_ge i 880008 with h | h87
  · exact s87.2 i (h86) h
  rcases Nat.lt_or_ge i 890008 with h | h88
  · exact s88.2 i (h87) h
  rcases Nat.lt_or_ge i 900008 with h | h89
  · exact s89.2 i (h88) h
  rcases Nat.lt_or_ge i 910008 with h | h90
  · exact s90.2 i (h89) h
  rcases Nat.lt_or_ge i 920008 with h | h91
  · exact s91.2 i (h90) h
  rcases Nat.lt_or_ge i 930008 with h | h92
  · exact s92.2 i (h91) h
  rcases Nat.lt_or_ge i 940008 with h | h93
  · exact s93.2 i (h92) h
  rcases Nat.lt_or_ge i 950008 with h | h94
  · exact s94.2 i (h93) h
  rcases Nat.lt_or_ge i 960008 with h | h95
  · exact s95.2 i (h94) h
  rcases Nat.lt_or_ge i 970008 with h | h96
  · exact s96.2 i (h95) h
  rcases Nat.lt_or_ge i 980008 with h | h97
  · exact s97.2 i (h96) h
  rcases Nat.lt_or_ge i 990008 with h | h98
  · exact s98.2 i (h97) h
  exact s99.2 i (h98) h2

end ScanA
