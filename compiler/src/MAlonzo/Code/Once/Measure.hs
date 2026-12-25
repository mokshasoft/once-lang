{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.Measure where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Nat.Show
import qualified MAlonzo.Code.Data.String.Base
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses
import qualified MAlonzo.Code.Once.CCC.Codegen.RoomChecks
import qualified MAlonzo.Code.Once.CCC.Codegen.StackDepth
import qualified MAlonzo.Code.Once.CCC.Codegen.StackDepthTable
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.Compile.Source
import qualified MAlonzo.Code.Once.CompileSrc
import qualified MAlonzo.Code.Once.IR
import qualified MAlonzo.Code.Once.LinCore.Bridge.Program.Build
import qualified MAlonzo.Code.Once.LinCore.Compile.Driver
import qualified MAlonzo.Code.Once.LinCore.Compile.ImageAndFile
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.Measure.Copies
import qualified MAlonzo.Code.Once.Measure.Image
import qualified MAlonzo.Code.Once.Parser.Module.Core
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Sub
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Target.Arch
import qualified MAlonzo.Code.Once.Target.Backend
import qualified MAlonzo.Code.Once.Target.Backends

-- Once.Measure.report-rooms
d_report'45'rooms_4 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer
d_report'45'rooms_4 ~v0 = du_report'45'rooms_4
du_report'45'rooms_4 :: Integer
du_report'45'rooms_4 = coe (64 :: Integer)
-- Once.Measure._.room-checks
d_room'45'checks_8 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_room'45'checks_8
  = coe
      MAlonzo.Code.Once.CCC.Codegen.RoomChecks.d_room'45'checks_232
      (\ v0 -> coe du_report'45'rooms_4)
-- Once.Measure.kind-name
d_kind'45'name_10 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_kind'45'name_10 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'call_144 v1
        -> coe ("call" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'clo_146
        -> coe ("closure-call" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'sig_148 v1
        -> coe ("sigop" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'entry_150 v1 v2
        -> coe ("entry" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'label_152 v1
        -> coe ("label" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'jump_154 v1
        -> coe ("jump" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'branch_156 v1
        -> coe ("branch" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'ret_158
        -> coe ("return" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'start_160 v1
        -> coe ("start" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'none_162
        -> coe ("other" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'top_164
        -> coe ("top-call" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Measure.first-fail
d_first'45'fail_12 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_374 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_first'45'fail_12 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe ("none" :: Data.Text.Text)
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_ok'45'at_554 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_226 (coe v1)
                   (coe v4))
                (coe v4))
             (coe
                d_first'45'fail_12 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_226 (coe v1)
                   (coe v4))
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v2)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (" " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (d_kind'45'name_10
                         (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_194 (coe v4)))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (" cost=" :: Data.Text.Text)
                         (coe
                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                            (coe
                               MAlonzo.Code.Data.Nat.Show.d_show_56
                               (MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_cost_480
                                  (coe v0)
                                  (coe
                                     MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_226 (coe v1)
                                     (coe v4))
                                  (coe v4)))
                            (coe
                               MAlonzo.Code.Data.String.Base.d__'43''43'__20
                               (" past=" :: Data.Text.Text)
                               (coe
                                  MAlonzo.Code.Data.Nat.Show.d_show_56
                                  (MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_pastO_414
                                     (coe v0)
                                     (coe
                                        MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_226 (coe v1)
                                        (coe v4))))))))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Measure.counts
d_counts_30 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_374 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_counts_30 v0 v1 v2 v3 v4 v5
  = case coe v2 of
      []
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("unbounded-entries=" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v3)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (" checked-calls=" :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v4)
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (" calls=" :: Data.Text.Text)
                         (coe MAlonzo.Code.Data.Nat.Show.d_show_56 v5)))))
      (:) v6 v7
        -> coe
             d_go_62 (coe v0) (coe v1) (coe v6) (coe v7) (coe v3) (coe v4)
             (coe v5)
             (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_194 (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Measure._.o′
d_o'8242'_60 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_374 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Integer ->
  Integer -> MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118
d_o'8242'_60 ~v0 v1 v2 ~v3 ~v4 ~v5 ~v6 = du_o'8242'_60 v1 v2
du_o'8242'_60 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118
du_o'8242'_60 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_own_226 (coe v0)
      (coe v1)
-- Once.Measure._.go
d_go_62 ::
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_374 ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Owner_118 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_go_62 v0 v1 v2 v3 v4 v5 v6 v7
  = let v8
          = d_counts_30
              (coe v0) (coe du_o'8242'_60 (coe v1) (coe v2)) (coe v3) (coe v4)
              (coe v5) (coe v6) in
    coe
      (case coe v7 of
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'call_144 v9
           -> coe
                d_counts_30 (coe v0) (coe du_o'8242'_60 (coe v1) (coe v2)) (coe v3)
                (coe v4)
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe
                      MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_chk_422 (coe v0)
                      (coe du_o'8242'_60 (coe v1) (coe v2)) (coe v9))
                   (coe addInt (coe (1 :: Integer)) (coe v5)) (coe v5))
                (coe addInt (coe (1 :: Integer)) (coe v6))
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'clo_146
           -> coe
                d_counts_30 (coe v0) (coe du_o'8242'_60 (coe v1) (coe v2)) (coe v3)
                (coe v4)
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe
                      MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_clo'45'chk_402 v0
                      (coe du_o'8242'_60 (coe v1) (coe v2)))
                   (coe addInt (coe (1 :: Integer)) (coe v5)) (coe v5))
                (coe addInt (coe (1 :: Integer)) (coe v6))
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'entry_150 v9 v10
           -> coe
                d_counts_30 (coe v0) (coe du_o'8242'_60 (coe v1) (coe v2)) (coe v3)
                (coe
                   MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                   (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_bnd_394 v0 v9)
                   (coe v4) (coe addInt (coe (1 :: Integer)) (coe v4)))
                (coe v5) (coe v6)
         _ -> coe v8)
-- Once.Measure.depth-diag
d_depth'45'diag_68 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_depth'45'diag_68 v0
  = coe
      d_go_76 (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.StackDepthTable.d_table_858
         (\ v1 -> coe du_report'45'rooms_4) (coe v0))
-- Once.Measure._.go
d_go_76 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_374 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_go_76 v0 v1
  = coe
      MAlonzo.Code.Data.String.Base.d__'43''43'__20
      ("depth-table: " :: Data.Text.Text)
      (coe
         MAlonzo.Code.Data.String.Base.d__'43''43'__20
         (coe
            MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
            (coe
               MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_consistent'63'_594
               (coe v1) (coe d_P_84 (coe v0) (coe v1)))
            (coe ("certified" :: Data.Text.Text))
            (coe ("FALLBACK" :: Data.Text.Text)))
         (coe
            MAlonzo.Code.Data.String.Base.d__'43''43'__20
            (" past0=" :: Data.Text.Text)
            (coe
               MAlonzo.Code.Data.String.Base.d__'43''43'__20
               (coe
                  MAlonzo.Code.Data.Nat.Show.d_show_56
                  (MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_past'8320'_400
                     (coe v1)))
               (coe
                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                  (" " :: Data.Text.Text)
                  (coe
                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                     (d_counts_30
                        (coe v1)
                        (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'start_120)
                        (coe v0) (coe (0 :: Integer)) (coe (0 :: Integer))
                        (coe (0 :: Integer)))
                     (coe
                        MAlonzo.Code.Data.String.Base.d__'43''43'__20
                        (" first-fail=" :: Data.Text.Text)
                        (d_first'45'fail_12
                           (coe v1)
                           (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'start_120)
                           (coe (0 :: Integer)) (coe d_P_84 (coe v0) (coe v1)))))))))
-- Once.Measure._._.P
d_P_84 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Depths_374 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_P_84 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Codegen.RoomChecks.d_checks_112 (coe v1)
      (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_o'45'start_120)
      (coe v0)
-- Once.Measure.at
d_at_88 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_at_88 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                    (coe
                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                       (MAlonzo.Code.Once.Measure.Image.d_show'45'stats_108
                          (coe
                             MAlonzo.Code.Once.Measure.Image.d_image'45'stats_106
                             (MAlonzo.Code.Once.CCC.Codegen.RoomChecks.d_room'45'checks_232
                                (\ v6 -> coe du_report'45'rooms_4)
                                (coe d_im_112 (coe v0) (coe v1) (coe v4) (coe v5)))))
                       (coe
                          MAlonzo.Code.Data.String.Base.d__'43''43'__20
                          ("\n" :: Data.Text.Text)
                          (coe
                             MAlonzo.Code.Data.String.Base.d__'43''43'__20
                             (d_depth'45'diag_68
                                (coe d_im_112 (coe v0) (coe v1) (coe v4) (coe v5)))
                             (coe
                                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                ("\n(built) " :: Data.Text.Text)
                                (coe
                                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                   (d_depth'45'diag_68
                                      (coe d_imc_114 (coe v0) (coe v1) (coe v4) (coe v5)))
                                   (coe
                                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                      ("\n" :: Data.Text.Text)
                                      (coe
                                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                         (coe
                                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                            ("copies: dups=" :: Data.Text.Text)
                                            (coe
                                               MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                               (coe
                                                  MAlonzo.Code.Data.Nat.Show.d_show_56
                                                  (MAlonzo.Code.Once.Measure.Copies.d_dups_790
                                                     (coe
                                                        MAlonzo.Code.Once.Measure.Copies.du_defs_894
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
                                                              (coe du_fmt_106 (coe v0))
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1710
                                                                 (coe v1)
                                                                 (coe
                                                                    MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                                        (coe du_tbl_110 (coe v0) (coe v1)))))
                                               (coe
                                                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                  (" dup-cells=" :: Data.Text.Text)
                                                  (coe
                                                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                     (coe
                                                        MAlonzo.Code.Data.Nat.Show.d_show_56
                                                        (MAlonzo.Code.Once.Measure.Copies.d_dup'45'cells_792
                                                           (coe
                                                              MAlonzo.Code.Once.Measure.Copies.du_defs_894
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354
                                                                 (coe
                                                                    MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
                                                                    (coe du_fmt_106 (coe v0))
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1710
                                                                       (coe v1)
                                                                       (coe
                                                                          MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                                              (coe du_tbl_110 (coe v0) (coe v1)))))
                                                     (coe
                                                        MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                        (" bcopy-cells=" :: Data.Text.Text)
                                                        (coe
                                                           MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                           (coe
                                                              MAlonzo.Code.Data.Nat.Show.d_show_56
                                                              (MAlonzo.Code.Once.Measure.Copies.d_bcopy'45'cells_794
                                                                 (coe
                                                                    MAlonzo.Code.Once.Measure.Copies.du_defs_894
                                                                    (coe
                                                                       MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
                                                                          (coe du_fmt_106 (coe v0))
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1710
                                                                             (coe v1)
                                                                             (coe
                                                                                MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                                                    (coe
                                                                       du_tbl_110 (coe v0)
                                                                       (coe v1)))))
                                                           (coe
                                                              MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                              (" clo-cells=" :: Data.Text.Text)
                                                              (coe
                                                                 MAlonzo.Code.Data.Nat.Show.d_show_56
                                                                 (MAlonzo.Code.Once.Measure.Copies.d_clo'45'cells_796
                                                                    (coe
                                                                       MAlonzo.Code.Once.Measure.Copies.du_defs_894
                                                                       (coe
                                                                          MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354
                                                                          (coe
                                                                             MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
                                                                             (coe
                                                                                du_fmt_106 (coe v0))
                                                                             (coe
                                                                                MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1710
                                                                                (coe v1)
                                                                                (coe
                                                                                   MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                                                       (coe
                                                                          du_tbl_110 (coe v0)
                                                                          (coe v1))))))))))))
                                         (coe
                                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                            ("\n" :: Data.Text.Text)
                                            (coe
                                               MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                               (coe
                                                  MAlonzo.Code.Once.Measure.Copies.du_show'45'sites_1000
                                                  (coe
                                                     MAlonzo.Code.Once.Measure.Copies.du_clo'45'sites_994
                                                     (coe
                                                        MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
                                                           (coe du_fmt_106 (coe v0))
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1710
                                                              (coe v1)
                                                              (coe
                                                                 MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                                     (coe du_tbl_110 (coe v0) (coe v1))))
                                               (coe
                                                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                  ("\n" :: Data.Text.Text)
                                                  (coe
                                                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                     (MAlonzo.Code.Once.Measure.Copies.d_lent'45'reach_1290
                                                        (coe du_fmt_106 (coe v0))
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_L_1354
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
                                                              (coe du_fmt_106 (coe v0))
                                                              (coe
                                                                 MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1710
                                                                 (coe v1)
                                                                 (coe
                                                                    MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                                                        (coe du_tbl_110 (coe v0) (coe v1)))
                                                     (coe
                                                        MAlonzo.Code.Data.List.Base.du_foldr_216
                                                        (coe
                                                           (\ v6 v7 ->
                                                              coe
                                                                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                                ("\nnot linear: " :: Data.Text.Text)
                                                                (coe
                                                                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                                                   v6 v7)))
                                                        (coe ("" :: Data.Text.Text))
                                                        (coe
                                                           MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.d_linearSites_276
                                                           (coe du_fmt_106 (coe v0))
                                                           (coe
                                                              MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1710
                                                              (coe v1)
                                                              (coe
                                                                 MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                                                           (coe v4) (coe v5))))))))))))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
             (coe
                MAlonzo.Code.Once.Measure.Image.d_show'45'stats_108
                (coe
                   MAlonzo.Code.Once.Measure.Image.d_image'45'stats_106
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Measure._.fmt
d_fmt_106 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6
d_fmt_106 v0 ~v1 ~v2 ~v3 = du_fmt_106 v0
du_fmt_106 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6
du_fmt_106 v0
  = coe MAlonzo.Code.Once.Target.Arch.d_arch'45'numerics_62 (coe v0)
-- Once.Measure._.dflt
d_dflt_108 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.LinCore.Compile.Driver.T_Setting_504
d_dflt_108 ~v0 ~v1 ~v2 ~v3 = du_dflt_108
du_dflt_108 ::
  MAlonzo.Code.Once.LinCore.Compile.Driver.T_Setting_504
du_dflt_108
  = coe
      MAlonzo.Code.Once.LinCore.Compile.Driver.C_setting_518
      (coe
         MAlonzo.Code.Once.LinCore.Compile.Driver.C_vcode_502
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'slab_430)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
-- Once.Measure._.tbl
d_tbl_110 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570
d_tbl_110 v0 v1 ~v2 ~v3 = du_tbl_110 v0 v1
du_tbl_110 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570
du_tbl_110 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_defs_1356
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.Program.Build.d_exprTable_1362
         (coe du_fmt_106 (coe v0))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.Program.Build.du_srcOrder_1710
            (coe v1) (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.Measure._.im
d_im_112 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_im_112 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Compile.Driver.d_settingImage_606
      (coe du_dflt_108) (coe du_fmt_106 (coe v0))
      (coe
         MAlonzo.Code.Once.Target.Backend.d_reg'45'ops_40
         (coe MAlonzo.Code.Once.Target.Backends.d_backend_6 (coe v0)))
      (coe MAlonzo.Code.Once.Target.Arch.d_arch'45'gp_64 (coe v0))
      (coe v1) (coe v2) (coe v3)
-- Once.Measure._.imc
d_imc_114 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  [MAlonzo.Code.Once.Compile.Source.T_CompiledSrc_58] ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Sub.T__'60''58'__8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758]
d_imc_114 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Compile.ImageAndFile.du_expandV_216
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandClasses.C_alloc'45'pool_432)
      (coe d_im_112 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.Measure.stats-src
d_stats'45'src_120 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_stats'45'src_120 v0 v1
  = case coe v1 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v2 -> coe v1
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v2
        -> coe
             d_at_88 (coe v0) (coe v2)
             (coe MAlonzo.Code.Once.CompileSrc.d_mainOf_1742 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.Measure.statsOf
d_statsOf_130 ::
  Bool ->
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_statsOf_130 ~v0 v1 v2 = du_statsOf_130 v1 v2
du_statsOf_130 ::
  MAlonzo.Code.Once.Target.Arch.T_Arch_6 ->
  MAlonzo.Code.Once.Parser.Module.Core.T_Resolved_8 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_statsOf_130 v0 v1
  = coe
      d_stats'45'src_120 (coe v0)
      (coe
         MAlonzo.Code.Once.CompileSrc.d_srcModule_1692
         (coe MAlonzo.Code.Once.IR.C_Heap_8)
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v1))
