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

module MAlonzo.Code.Once.CCC.Codegen.PushCheck where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Nat.Show
import qualified MAlonzo.Code.Data.String.Base
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones
import qualified MAlonzo.Code.Once.CCC.Codegen.StackDepth
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.Flat
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore

-- Once.CCC.Codegen.PushCheck._.InI
d_InI_12 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18) ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> ()
d_InI_12 = erased
-- Once.CCC.Codegen.PushCheck._.OutI
d_OutI_14 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18) ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> ()
d_OutI_14 = erased
-- Once.CCC.Codegen.PushCheck._.ProI
d_ProI_16 a0 a1 a2 a3 a4 a5 = ()
-- Once.CCC.Codegen.PushCheck._.PushCert
d_PushCert_18 a0 a1 = ()
-- Once.CCC.Codegen.PushCheck._.Zone
d_Zone_22 a0 = ()
-- Once.CCC.Codegen.PushCheck._.inPlain
d_inPlain_28 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_inPlain_28 ~v0 = du_inPlain_28
du_inPlain_28 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
du_inPlain_28
  = coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.du_inPlain_28
-- Once.CCC.Codegen.PushCheck._.pushOnly
d_pushOnly_36 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_pushOnly_36 ~v0 = du_pushOnly_36
du_pushOnly_36 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
du_pushOnly_36
  = coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.du_pushOnly_32
-- Once.CCC.Codegen.PushCheck._.PushCert.cred
d_cred_54 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_210 ->
  Integer -> Integer
d_cred_54 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.d_cred_222 (coe v0)
-- Once.CCC.Codegen.PushCheck._.PushCert.rules
d_rules_56 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_210 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ZoneRules_120
d_rules_56 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.d_rules_224 (coe v0)
-- Once.CCC.Codegen.PushCheck._.PushCert.zone
d_zone_70 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_210 ->
  Integer -> MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
d_zone_70 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.d_zone_220 (coe v0)
-- Once.CCC.Codegen.PushCheck._.fetch
d_fetch_96 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700
d_fetch_96 ~v0 = du_fetch_96
du_fetch_96 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700
du_fetch_96 = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_fetch_306
-- Once.CCC.Codegen.PushCheck._.find-label
d_find'45'label_100 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Maybe Integer
d_find'45'label_100 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
-- Once.CCC.Codegen.PushCheck.∧₁
d_'8743''8321'_106 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''8321'_106 = erased
-- Once.CCC.Codegen.PushCheck.∧₂
d_'8743''8322'_112 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''8322'_112 = erased
-- Once.CCC.Codegen.PushCheck.imp
d_imp_116 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> Bool -> Bool
d_imp_116 ~v0 v1 v2 = du_imp_116 v1 v2
du_imp_116 :: Bool -> Bool -> Bool
du_imp_116 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0) (coe v1)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
-- Once.CCC.Codegen.PushCheck.imp-e
d_imp'45'e_126 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_imp'45'e_126 = erased
-- Once.CCC.Codegen.PushCheck.not-e
d_not'45'e_132 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_not'45'e_132 = erased
-- Once.CCC.Codegen.PushCheck.t≢f
d_t'8802'f_136 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> () -> AgdaAny
d_t'8802'f_136 ~v0 ~v1 ~v2 = du_t'8802'f_136
du_t'8802'f_136 :: AgdaAny
du_t'8802'f_136 = MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.leb
d_leb_142 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_leb_142 ~v0 v1 ~v2 ~v3 = du_leb_142 v1
du_leb_142 :: Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_leb_142 v0
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''7495''8658''8804'_2854
      (coe v0)
-- Once.CCC.Codegen.PushCheck._==Z_
d__'61''61'Z__150 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d__'61''61'Z__150 ~v0 v1 v2 = du__'61''61'Z__150 v1 v2
du__'61''61'Z__150 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du__'61''61'Z__150 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20
           -> case coe v1 of
                MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v2
         MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22
           -> case coe v1 of
                MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v2
         MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'in_24
           -> case coe v1 of
                MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'in_24
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v2
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Codegen.PushCheck.==Z-ok
d_'61''61'Z'45'ok_156 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'61''61'Z'45'ok_156 = erased
-- Once.CCC.Codegen.PushCheck.isOut
d_isOut_158 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_isOut_158 ~v0 v1 = du_isOut_158 v1
du_isOut_158 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_isOut_158 v0
  = coe
      du__'61''61'Z__150 (coe v0)
      (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20)
-- Once.CCC.Codegen.PushCheck.isPro
d_isPro_160 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_isPro_160 ~v0 v1 = du_isPro_160 v1
du_isPro_160 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_isPro_160 v0
  = coe
      du__'61''61'Z__150 (coe v0)
      (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22)
-- Once.CCC.Codegen.PushCheck.isIn
d_isIn_162 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_isIn_162 ~v0 v1 = du_isIn_162 v1
du_isIn_162 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_isIn_162 v0
  = coe
      du__'61''61'Z__150 (coe v0)
      (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'in_24)
-- Once.CCC.Codegen.PushCheck.notPro
d_notPro_164 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_notPro_164 ~v0 v1 = du_notPro_164 v1
du_notPro_164 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_notPro_164 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_isPro_160 (coe v0))
-- Once.CCC.Codegen.PushCheck.notIn
d_notIn_166 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_notIn_166 ~v0 v1 = du_notIn_166 v1
du_notIn_166 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_notIn_166 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_isIn_162 (coe v0))
-- Once.CCC.Codegen.PushCheck.notIn-ok
d_notIn'45'ok_180 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_notIn'45'ok_180 ~v0 v1 ~v2 = du_notIn'45'ok_180 v1
du_notIn'45'ok_180 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_notIn'45'ok_180 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.notPro-of
d_notPro'45'of_184 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_notPro'45'of_184 = erased
-- Once.CCC.Codegen.PushCheck.isLroom
d_isLroom_186 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_isLroom_186 ~v0 v1 = du_isLroom_186 v1
du_isLroom_186 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
du_isLroom_186 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3728 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_872 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.PushCheck.isR0
d_isR0_188 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> Integer -> Bool
d_isR0_188 ~v0 v1 v2 = du_isR0_188 v1 v2
du_isR0_188 :: Integer -> Integer -> Bool
du_isR0_188 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         0 -> case coe v1 of
                0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v2
         _ -> coe v2)
-- Once.CCC.Codegen.PushCheck.proAhead
d_proAhead_190 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] -> Bool
d_proAhead_190 ~v0 v1 = du_proAhead_190 v1
du_proAhead_190 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] -> Bool
du_proAhead_190 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         (:) v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3724 v4
                  -> case coe v4 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_room_3670 v5 v6
                         -> case coe v5 of
                              0 -> case coe v6 of
                                     0 -> coe du_proAhead_190 (coe v3)
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> MAlonzo.RTE.mazUnreachableError
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3728 v4
                  -> case coe v4 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_872 v5
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.PushCheck.zoneHere
d_zoneHere_194 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
d_zoneHere_194 ~v0 v1 v2 v3 = du_zoneHere_194 v1 v2 v3
du_zoneHere_194 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
du_zoneHere_194 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720 v3
        -> case coe v3 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3618 v4 v5
               -> case coe v5 of
                    0 -> coe
                           MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                           (coe du_proAhead_190 (coe v2))
                           (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22)
                           (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20)
                    _ -> coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20
             _ -> coe v0
      _ -> coe v0
-- Once.CCC.Codegen.PushCheck.zoneNext
d_zoneNext_200 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
d_zoneNext_200 ~v0 v1 v2 = du_zoneNext_200 v1 v2
du_zoneNext_200 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
du_zoneNext_200 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3728 v2
               -> case coe v2 of
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_872 v3
                      -> coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'in_24
                    _ -> coe v0
             _ -> coe v0
      _ -> coe v0
-- Once.CCC.Codegen.PushCheck.zones
d_zones_204 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18]
d_zones_204 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             du_zs_216 (coe v0) (coe du_zoneHere_194 (coe v1) (coe v3) (coe v4))
             (coe v3) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck._.zs
d_zs_216 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18]
d_zs_216 v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_zs_216 v0 v4 v5 v6
du_zs_216 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18]
du_zs_216 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
      (coe
         d_zones_204 (coe v0) (coe du_zoneNext_200 (coe v1) (coe v2))
         (coe v3))
-- Once.CCC.Codegen.PushCheck.Lbls
d_Lbls_224 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 -> ()
d_Lbls_224 = erased
-- Once.CCC.Codegen.PushCheck.look
d_look_226 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer
d_look_226 ~v0 v1 v2 = du_look_226 v1 v2
du_look_226 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer
du_look_226 v0 v1
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe
                       MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7477'__58 (coe v4)
                       (coe v1))
                    (coe v5) (coe du_look_226 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.credStep
d_credStep_236 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  Integer
d_credStep_236 ~v0 v1 v2 v3 = du_credStep_236 v1 v2 v3
du_credStep_236 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  Integer
du_credStep_236 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720 v3
        -> case coe v3 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3612 v4
               -> coe du_look_226 (coe v0) (coe v4)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3614 v4
               -> coe
                    MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                    (coe du_look_226 (coe v0) (coe v4)) (coe v1)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3616 v4 v5 v6
               -> coe
                    MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                    (coe du_look_226 (coe v0) (coe v6)) (coe v1)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3620 v4
               -> coe (0 :: Integer)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3630 v4
               -> coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v1 (1 :: Integer)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3634 v4
               -> coe addInt (coe (1 :: Integer)) (coe v1)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3636 v4
               -> coe
                    MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe (1 :: Integer))
                    (coe v1)
             _ -> coe v1
      _ -> coe v1
-- Once.CCC.Codegen.PushCheck.addL
d_addL_276 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_addL_276 ~v0 v1 v2 v3 = du_addL_276 v1 v2 v3
du_addL_276 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_addL_276 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720 v3
        -> case coe v3 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3610 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v1))
                    (coe v0)
             _ -> coe v0
      _ -> coe v0
-- Once.CCC.Codegen.PushCheck.Back
d_Back_286 a0 = ()
data T_Back_286
  = C_back_300 [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] Integer
               [Integer]
-- Once.CCC.Codegen.PushCheck.Back.lbls
d_lbls_294 ::
  T_Back_286 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_lbls_294 v0
  = case coe v0 of
      C_back_300 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.Back.top
d_top_296 :: T_Back_286 -> Integer
d_top_296 v0
  = case coe v0 of
      C_back_300 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.Back.tbl
d_tbl_298 :: T_Back_286 -> [Integer]
d_tbl_298 v0
  = case coe v0 of
      C_back_300 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.backStep
d_backStep_302 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  T_Back_286 -> T_Back_286
d_backStep_302 ~v0 v1 v2 = du_backStep_302 v1 v2
du_backStep_302 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  T_Back_286 -> T_Back_286
du_backStep_302 v0 v1
  = case coe v1 of
      C_back_300 v2 v3 v4
        -> coe
             du_at_316 (coe v0) (coe v2) (coe v4)
             (coe du_credStep_236 (coe v2) (coe v3) (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck._.at
d_at_316 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> [Integer] -> Integer -> T_Back_286
d_at_316 ~v0 v1 v2 ~v3 v4 v5 = du_at_316 v1 v2 v4 v5
du_at_316 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [Integer] -> Integer -> T_Back_286
du_at_316 v0 v1 v2 v3
  = coe
      C_back_300 (coe du_addL_276 (coe v1) (coe v3) (coe v0)) (coe v3)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3) (coe v2))
-- Once.CCC.Codegen.PushCheck.creds
d_creds_320 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  T_Back_286
d_creds_320 ~v0 v1 = du_creds_320 v1
du_creds_320 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  T_Back_286
du_creds_320 v0
  = case coe v0 of
      [] -> coe C_back_300 (coe v0) (coe (0 :: Integer)) (coe v0)
      (:) v1 v2
        -> coe du_backStep_302 (coe v1) (coe du_creds_320 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.lookupD
d_lookupD_328 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () -> AgdaAny -> [AgdaAny] -> Integer -> AgdaAny
d_lookupD_328 ~v0 ~v1 v2 v3 v4 = du_lookupD_328 v2 v3 v4
du_lookupD_328 :: AgdaAny -> [AgdaAny] -> Integer -> AgdaAny
du_lookupD_328 v0 v1 v2
  = case coe v1 of
      [] -> coe v0
      (:) v3 v4
        -> case coe v2 of
             0 -> coe v3
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe (coe du_lookupD_328 (coe v0) (coe v4) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.Z
d_Z_346 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer -> MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
d_Z_346 v0 v1
  = coe
      du_lookupD_328
      (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20)
      (coe
         d_zones_204 (coe v0)
         (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20)
         (coe v1))
-- Once.CCC.Codegen.PushCheck.At.C
d_C_348 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer -> Integer
d_C_348 ~v0 v1 = du_C_348 v1
du_C_348 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer -> Integer
du_C_348 v0
  = coe
      du_lookupD_328 (coe (0 :: Integer))
      (coe d_tbl_298 (coe du_creds_320 (coe v0)))
-- Once.CCC.Codegen.PushCheck.At.jt
d_jt_350 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_jt_350 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe du__'61''61'Z__150 (coe d_Z_346 v0 v1 v4) (coe v3)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.jt-ok
d_jt'45'ok_362 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jt'45'ok_362 = erased
-- Once.CCC.Codegen.PushCheck.At.cl
d_cl_370 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe Integer -> Integer -> Bool
d_cl_370 ~v0 v1 v2 v3 = du_cl_370 v1 v2 v3
du_cl_370 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe Integer -> Integer -> Bool
du_cl_370 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe du_C_348 v0 v3)
             (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.cl-ok
d_cl'45'ok_382 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_cl'45'ok_382 ~v0 v1 ~v2 v3 ~v4 ~v5 ~v6 = du_cl'45'ok_382 v1 v3
du_cl'45'ok_382 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_cl'45'ok_382 v0 v1 = coe du_leb_142 (coe du_C_348 v0 v1)
-- Once.CCC.Codegen.PushCheck.At.fallC
d_fallC_390 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_fallC_390 v0 v1 v2 v3
  = coe
      du_imp_116
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_falls'45'k_256
            (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_194 (coe v3)))
         (coe du_notPro_164 (coe d_Z_346 v0 v1 v2)))
      (coe
         du__'61''61'Z__150
         (coe d_Z_346 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
         (coe d_Z_346 v0 v1 v2))
-- Once.CCC.Codegen.PushCheck.At.jumpC
d_jumpC_396 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
d_jumpC_396 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'jump_154 v5
           -> coe
                d_jt_350 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                   (coe v1) (coe v5))
                (coe d_Z_346 v0 v1 v2)
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'branch_156 v5
           -> coe
                d_jt_350 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                   (coe v1) (coe v5))
                (coe d_Z_346 v0 v1 v2)
         _ -> coe v4)
-- Once.CCC.Codegen.PushCheck.At.entryC
d_entryC_408 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_entryC_408 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3618 v6 v7
                  -> coe du_notIn_166 (coe d_Z_346 v0 v1 v2)
                _ -> coe v4
         _ -> coe v4)
-- Once.CCC.Codegen.PushCheck.At.outC
d_outC_414 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_outC_414 v0 v1 v2 v3
  = coe
      du_imp_116 (coe du_isOut_158 (coe d_Z_346 v0 v1 v2))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_isLroom_186 (coe v3)))
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe
               MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.du_pushOnly_32
               (coe v3))))
-- Once.CCC.Codegen.PushCheck.At.proI
d_proI_420 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_proI_420 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3618 v6 v7
                  -> case coe v7 of
                       0 -> coe
                              du__'61''61'Z__150
                              (coe d_Z_346 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
                              (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22)
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3724 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_room_3670 v6 v7
                  -> case coe v6 of
                       0 -> case coe v7 of
                              0 -> coe
                                     du__'61''61'Z__150
                                     (coe d_Z_346 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
                                     (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22)
                              _ -> coe v4
                       _ -> coe v4
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3728 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_872 v6
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          du__'61''61'Z__150
                          (coe d_Z_346 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
                          (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'in_24))
                       (coe
                          MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                          (coe du_C_348 v1 (addInt (coe (1 :: Integer)) (coe v2))) (coe v6))
                _ -> coe v4
         _ -> coe v4)
-- Once.CCC.Codegen.PushCheck.At.proC
d_proC_432 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_proC_432 v0 v1 v2 v3
  = coe
      du_imp_116 (coe du_isPro_160 (coe d_Z_346 v0 v1 v2))
      (coe d_proI_420 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.CCC.Codegen.PushCheck.At.keepsC
d_keepsC_438 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer -> Bool
d_keepsC_438 ~v0 v1 v2 = du_keepsC_438 v1 v2
du_keepsC_438 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer -> Bool
du_keepsC_438 v0 v1
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
      (coe du_C_348 v0 (addInt (coe (1 :: Integer)) (coe v1)))
      (coe du_C_348 v0 v1)
-- Once.CCC.Codegen.PushCheck.At.inI
d_inI_442 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_inI_442 v0 v1 v2 v3
  = let v4
          = MAlonzo.Code.Data.Bool.Base.d__'8743'__24
              (coe
                 MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.du_inPlain_28 (coe v3))
              (coe du_keepsC_438 (coe v1) (coe v2)) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3612 v6
                  -> coe
                       du_cl_370 (coe v1)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                          (coe v1) (coe v6))
                       (coe du_C_348 v1 v2)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3614 v6
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          du_cl_370 (coe v1)
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                             (coe v1) (coe v6))
                          (coe du_C_348 v1 v2))
                       (coe du_keepsC_438 (coe v1) (coe v2))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3616 v6 v7 v8
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          du_cl_370 (coe v1)
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                             (coe v1) (coe v8))
                          (coe du_C_348 v1 v2))
                       (coe du_keepsC_438 (coe v1) (coe v2))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3620 v6
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3630 v6
                  -> coe
                       MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                       (coe du_C_348 v1 (addInt (coe (1 :: Integer)) (coe v2)))
                       (coe addInt (coe (1 :: Integer)) (coe du_C_348 v1 v2))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3634 v6
                  -> coe
                       MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                       (coe
                          addInt (coe (1 :: Integer))
                          (coe du_C_348 v1 (addInt (coe (1 :: Integer)) (coe v2))))
                       (coe du_C_348 v1 v2)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3636 v6
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe (1 :: Integer))
                          (coe du_C_348 v1 v2))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe du_keepsC_438 (coe v1) (coe v2))
                          (coe
                             d_jt_350 (coe v0) (coe v1)
                             (coe
                                MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'fn_300 (coe v0)
                                (coe v1) (coe v6))
                             (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22)))
                _ -> coe v4
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3724 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_room_3670 v6 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe du_isR0_188 (coe v6) (coe v7))
                       (coe du_keepsC_438 (coe v1) (coe v2))
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> coe v4)
-- Once.CCC.Codegen.PushCheck.At.inC
d_inC_476 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_inC_476 v0 v1 v2 v3
  = coe
      du_imp_116 (coe du_isIn_162 (coe d_Z_346 v0 v1 v2))
      (coe d_inI_442 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.CCC.Codegen.PushCheck.At.okAt
d_okAt_482 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_okAt_482 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe d_fallC_390 (coe v0) (coe v1) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            d_jumpC_396 (coe v0) (coe v1) (coe v2)
            (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_194 (coe v3)))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe d_entryC_408 (coe v0) (coe v1) (coe v2) (coe v3))
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8743'__24
               (coe d_outC_414 (coe v0) (coe v1) (coe v2) (coe v3))
               (coe
                  MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                  (coe d_proC_432 (coe v0) (coe v1) (coe v2) (coe v3))
                  (coe d_inC_476 (coe v0) (coe v1) (coe v2) (coe v3))))))
-- Once.CCC.Codegen.PushCheck.At.jumpS
d_jumpS_496 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jumpS_496 = erased
-- Once.CCC.Codegen.PushCheck.At.proS
d_proS_576 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_46
d_proS_576 ~v0 v1 v2 v3 ~v4 = du_proS_576 v1 v2 v3
du_proS_576 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_46
du_proS_576 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720 v3
        -> coe
             seq (coe v3)
             (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_pro'45'entry_52)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3724 v3
        -> coe
             seq (coe v3)
             (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_pro'45'room_54)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3728 v3
        -> coe
             seq (coe v3)
             (coe
                MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_pro'45'lroom_58
                (coe
                   du_leb_142
                   (coe du_C_348 v0 (addInt (coe (1 :: Integer)) (coe v1)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.plain
d_plain_660 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_plain_660 ~v0 v1 v2 ~v3 ~v4 = du_plain_660 v1 v2
du_plain_660 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_plain_660 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
      (coe
         du_leb_142
         (coe du_C_348 v0 (addInt (coe (1 :: Integer)) (coe v1))))
-- Once.CCC.Codegen.PushCheck.At.r0-ok
d_r0'45'ok_672 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r0'45'ok_672 = erased
-- Once.CCC.Codegen.PushCheck.At.inS
d_inS_678 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_inS_678 ~v0 v1 v2 v3 ~v4 = du_inS_678 v1 v2 v3
du_inS_678 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  AgdaAny
du_inS_678 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702 v3 v4
        -> coe du_plain_660 (coe v0) (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704 v3 v4
        -> coe du_plain_660 (coe v0) (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3706
        -> coe du_plain_660 (coe v0) (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3712 v3 v4 v5
        -> coe du_plain_660 (coe v0) (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3714
        -> coe du_plain_660 (coe v0) (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3716 v3 v4
        -> coe du_plain_660 (coe v0) (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3718 v3
        -> coe du_plain_660 (coe v0) (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720 v3
        -> case coe v3 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3610 v4
               -> coe du_plain_660 (coe v0) (coe v1)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3612 v4
               -> coe (\ v5 v6 -> coe du_cl'45'ok_382 (coe v0) (coe v5))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3614 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe (\ v5 v6 -> coe du_cl'45'ok_382 (coe v0) (coe v5)))
                    (coe
                       du_leb_142
                       (coe du_C_348 v0 (addInt (coe (1 :: Integer)) (coe v1))))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3616 v4 v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe (\ v7 v8 -> coe du_cl'45'ok_382 (coe v0) (coe v7)))
                    (coe
                       du_leb_142
                       (coe du_C_348 v0 (addInt (coe (1 :: Integer)) (coe v1))))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3618 v4 v5
               -> coe du_plain_660 (coe v0) (coe v1)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3620 v4
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3622 v4
               -> coe du_plain_660 (coe v0) (coe v1)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3624 v4 v5
               -> coe du_plain_660 (coe v0) (coe v1)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3626
               -> coe du_plain_660 (coe v0) (coe v1)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3628 v4
               -> coe du_plain_660 (coe v0) (coe v1)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3630 v4
               -> coe
                    du_leb_142 (coe du_C_348 v0 (addInt (coe (1 :: Integer)) (coe v1)))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3632 v4 v5
               -> coe du_plain_660 (coe v0) (coe v1)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3634 v4
               -> coe
                    du_leb_142
                    (coe
                       addInt (coe (1 :: Integer))
                       (coe du_C_348 v0 (addInt (coe (1 :: Integer)) (coe v1))))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3636 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe du_leb_142 (coe (1 :: Integer)))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          du_leb_142
                          (coe du_C_348 v0 (addInt (coe (1 :: Integer)) (coe v1))))
                       erased)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3722 v3
        -> coe du_plain_660 (coe v0) (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3724 v3
        -> coe
             seq (coe v3)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                (coe
                   du_leb_142
                   (coe du_C_348 v0 (addInt (coe (1 :: Integer)) (coe v1)))))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3726 v3 v4 v5
        -> coe du_plain_660 (coe v0) (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3728 v3
        -> coe du_plain_660 (coe v0) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.allFrom
d_allFrom_850 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] -> Bool
d_allFrom_850 ~v0 ~v1 v2 v3 v4 = du_allFrom_850 v2 v3 v4
du_allFrom_850 ::
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] -> Bool
du_allFrom_850 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24 (coe v0 v1 v3)
             (coe
                du_allFrom_850 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.allFrom-at
d_allFrom'45'at_874 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_allFrom'45'at_874 = erased
-- Once.CCC.Codegen.PushCheck.pushOK?
d_pushOK'63'_918 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] -> Bool
d_pushOK'63'_918 v0 v1
  = coe
      du_allFrom_850 (coe d_okAt_482 (coe v0) (coe v1))
      (coe (0 :: Integer)) (coe v1)
-- Once.CCC.Codegen.PushCheck.pushCert
d_pushCert_924 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_210
d_pushCert_924 v0 v1 ~v2 = du_pushCert_924 v0 v1
du_pushCert_924 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_210
du_pushCert_924 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_constructor_240
      (coe d_Z_346 (coe v0) (coe v1)) (coe du_C_348 (coe v1))
      (coe
         MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_constructor_206
         (\ v2 v3 v4 v5 -> coe du_notIn'45'ok_180 (coe d_Z_346 v0 v1 v2))
         (\ v2 v3 v4 v5 -> coe du_out'45'i_1094)
         (\ v2 v3 v4 v5 -> coe du_proS_576 (coe v1) (coe v2) (coe v3))
         (\ v2 v3 v4 v5 -> coe du_inS_678 (coe v1) (coe v2) (coe v3)))
-- Once.CCC.Codegen.PushCheck._._.C
d_C_936 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> Integer
d_C_936 ~v0 v1 ~v2 = du_C_936 v1
du_C_936 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer -> Integer
du_C_936 v0 = coe du_C_348 (coe v0)
-- Once.CCC.Codegen.PushCheck._._.Z
d_Z_938 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
d_Z_938 v0 v1 ~v2 = du_Z_938 v0 v1
du_Z_938 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer -> MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
du_Z_938 v0 v1 = coe d_Z_346 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.allFrom
d_allFrom_940 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] -> Bool
d_allFrom_940 ~v0 ~v1 ~v2 = du_allFrom_940
du_allFrom_940 ::
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] -> Bool
du_allFrom_940 = coe du_allFrom_850
-- Once.CCC.Codegen.PushCheck._._.allFrom-at
d_allFrom'45'at_942 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_allFrom'45'at_942 = erased
-- Once.CCC.Codegen.PushCheck._._.cl
d_cl_944 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer -> Integer -> Bool
d_cl_944 ~v0 v1 ~v2 = du_cl_944 v1
du_cl_944 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe Integer -> Integer -> Bool
du_cl_944 v0 = coe du_cl_370 (coe v0)
-- Once.CCC.Codegen.PushCheck._._.cl-ok
d_cl'45'ok_946 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_cl'45'ok_946 ~v0 v1 ~v2 = du_cl'45'ok_946 v1
du_cl'45'ok_946 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_cl'45'ok_946 v0 v1 v2 v3 v4 v5 = coe du_cl'45'ok_382 (coe v0) v2
-- Once.CCC.Codegen.PushCheck._._.entryC
d_entryC_948 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_entryC_948 v0 v1 ~v2 = du_entryC_948 v0 v1
du_entryC_948 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
du_entryC_948 v0 v1 = coe d_entryC_408 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.fallC
d_fallC_950 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_fallC_950 v0 v1 ~v2 = du_fallC_950 v0 v1
du_fallC_950 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
du_fallC_950 v0 v1 = coe d_fallC_390 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.inC
d_inC_952 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_inC_952 v0 v1 ~v2 = du_inC_952 v0 v1
du_inC_952 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
du_inC_952 v0 v1 = coe d_inC_476 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.inI
d_inI_954 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_inI_954 v0 v1 ~v2 = du_inI_954 v0 v1
du_inI_954 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
du_inI_954 v0 v1 = coe d_inI_442 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.inS
d_inS_956 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_inS_956 ~v0 v1 ~v2 = du_inS_956 v1
du_inS_956 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
du_inS_956 v0 v1 v2 v3 = coe du_inS_678 (coe v0) v1 v2
-- Once.CCC.Codegen.PushCheck._._.jt
d_jt_958 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_jt_958 v0 v1 ~v2 = du_jt_958 v0 v1
du_jt_958 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_jt_958 v0 v1 = coe d_jt_350 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.jt-ok
d_jt'45'ok_960 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jt'45'ok_960 = erased
-- Once.CCC.Codegen.PushCheck._._.jumpC
d_jumpC_962 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
d_jumpC_962 v0 v1 ~v2 = du_jumpC_962 v0 v1
du_jumpC_962 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
du_jumpC_962 v0 v1 = coe d_jumpC_396 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.jumpS
d_jumpS_964 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jumpS_964 = erased
-- Once.CCC.Codegen.PushCheck._._.keepsC
d_keepsC_966 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer -> Bool
d_keepsC_966 ~v0 v1 ~v2 = du_keepsC_966 v1
du_keepsC_966 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer -> Bool
du_keepsC_966 v0 = coe du_keepsC_438 (coe v0)
-- Once.CCC.Codegen.PushCheck._._.okAt
d_okAt_968 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_okAt_968 v0 v1 ~v2 = du_okAt_968 v0 v1
du_okAt_968 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
du_okAt_968 v0 v1 = coe d_okAt_482 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.outC
d_outC_970 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_outC_970 v0 v1 ~v2 = du_outC_970 v0 v1
du_outC_970 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
du_outC_970 v0 v1 = coe d_outC_414 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.proC
d_proC_972 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_proC_972 v0 v1 ~v2 = du_proC_972 v0 v1
du_proC_972 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
du_proC_972 v0 v1 = coe d_proC_432 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.proI
d_proI_974 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_proI_974 v0 v1 ~v2 = du_proI_974 v0 v1
du_proI_974 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
du_proI_974 v0 v1 = coe d_proI_420 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.proS
d_proS_976 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_46
d_proS_976 ~v0 v1 ~v2 = du_proS_976 v1
du_proS_976 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_46
du_proS_976 v0 v1 v2 v3 = coe du_proS_576 (coe v0) v1 v2
-- Once.CCC.Codegen.PushCheck._.at
d_at_982 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_at_982 = erased
-- Once.CCC.Codegen.PushCheck._.fall
d_fall_994 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fall_994 = erased
-- Once.CCC.Codegen.PushCheck._.rest
d_rest_1006 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rest_1006 = erased
-- Once.CCC.Codegen.PushCheck._.entry
d_entry_1018 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_entry_1018 = erased
-- Once.CCC.Codegen.PushCheck._.rest2
d_rest2_1030 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rest2_1030 = erased
-- Once.CCC.Codegen.PushCheck._.outc
d_outc_1042 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_outc_1042 = erased
-- Once.CCC.Codegen.PushCheck._.pro
d_pro_1054 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pro_1054 = erased
-- Once.CCC.Codegen.PushCheck._.in′
d_in'8242'_1066 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_in'8242'_1066 = erased
-- Once.CCC.Codegen.PushCheck._.fl-pre
d_fl'45'pre_1078 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'pre_1078 = erased
-- Once.CCC.Codegen.PushCheck._.out-i
d_out'45'i_1094 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_out'45'i_1094 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_out'45'i_1094
du_out'45'i_1094 :: MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_out'45'i_1094
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe (\ v0 v1 -> coe du_t'8802'f_136)) erased
-- Once.CCC.Codegen.PushCheck._._.both
d_both_1108 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_both_1108 = erased
-- Once.CCC.Codegen.PushCheck.showN
d_showN_1170 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showN_1170 ~v0 = du_showN_1170
du_showN_1170 ::
  Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showN_1170 = coe MAlonzo.Code.Data.Nat.Show.d_show_56
-- Once.CCC.Codegen.PushCheck.showZ
d_showZ_1172 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showZ_1172 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20
        -> coe ("out" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22
        -> coe ("pro" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'in_24
        -> coe ("in" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.tagC
d_tagC_1174 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_3608 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_tagC_1174 ~v0 v1 = du_tagC_1174 v1
du_tagC_1174 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_3608 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_tagC_1174 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3610 v1
        -> coe ("label" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3612 v1
        -> coe ("jmp" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3614 v1
        -> coe ("btz" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3616 v1 v2 v3
        -> coe ("breg" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3618 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("entry/" :: Data.Text.Text) (coe du_showN_1170 v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3620 v1
        -> coe ("ret" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3622 v1
        -> coe ("call" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3624 v1 v2
        -> coe ("start" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3626
        -> coe ("leave" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3628 v1
        -> coe ("push" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3630 v1
        -> coe ("pop" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3632 v1 v2
        -> coe ("push-at" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3634 v1
        -> coe ("keep" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3636 v1
        -> coe ("call-top" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.tagL
d_tagL_1186 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_860 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_tagL_1186 ~v0 v1 = du_tagL_1186 v1
du_tagL_1186 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_860 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_tagL_1186 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_862 v1 v2
        -> coe ("l-take" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'give_864 v1 v2
        -> coe ("l-give" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_866 v1 v2
        -> coe ("l-bump" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_868 v1 v2
        -> coe ("l-bumpt" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_870
        -> coe ("l-fits" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_872 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("l-room/" :: Data.Text.Text) (coe du_showN_1170 v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'link_874 v1 v2
        -> coe ("l-link" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.tagI
d_tagI_1190 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_tagI_1190 ~v0 v1 = du_tagI_1190 v1
du_tagI_1190 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_tagI_1190 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("load/" :: Data.Text.Text) (coe du_tagS_1198 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3704 v1 v2
        -> coe ("store" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3706
        -> coe ("call-closure" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3712 v1 v2 v3
        -> coe ("sigop" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3714
        -> coe ("save-closure-reg" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3716 v1 v2
        -> coe ("alloc-heap" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3718 v1
        -> coe ("reg-op" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3720 v1
        -> coe du_tagC_1174 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3722 v1
        -> coe ("free-heap" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3724 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_room_3670 v2 v3
               -> coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                    ("room/" :: Data.Text.Text)
                    (coe
                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                       (coe du_showN_1170 v2)
                       (coe
                          MAlonzo.Code.Data.String.Base.d__'43''43'__20
                          ("," :: Data.Text.Text) (coe du_showN_1170 v3)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3726 v1 v2 v3
        -> coe ("free-chain" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3728 v1
        -> coe du_tagL_1186 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck._.tagS
d_tagS_1198 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_tagS_1198 ~v0 ~v1 ~v2 v3 = du_tagS_1198 v3
du_tagS_1198 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_tagS_1198 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3682 v1
        -> coe ("reg" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684 v1
        -> coe ("word" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3686 v1
        -> coe ("addr-slot" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_3688 v1 v2
        -> coe ("addr-at" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_3690 v1
        -> coe ("tag" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'const_3696 v1 v2 v3
        -> coe ("const" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_3698 v1
        -> coe ("code" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.yn1
d_yn1_1208 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_yn1_1208 ~v0 v1 v2 = du_yn1_1208 v1 v2
du_yn1_1208 ::
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_yn1_1208 v0 v1
  = if coe v0
      then coe ("" :: Data.Text.Text)
      else coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (" " :: Data.Text.Text) v1
-- Once.CCC.Codegen.PushCheck.around
d_around_1212 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_around_1212 v0 v1 v2 v3
  = case coe v3 of
      0 -> coe ("" :: Data.Text.Text)
      _ -> let v4 = subInt (coe v3) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe
                   du_at_1228 (coe v0) (coe v1) (coe v2)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.Flat.du_fetch_306 (coe v1) (coe v2)))
                (d_around_1212
                   (coe v0) (coe v1) (coe addInt (coe (1 :: Integer)) (coe v2))
                   (coe v4)))
-- Once.CCC.Codegen.PushCheck._.at
d_at_1228 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_at_1228 v0 v1 v2 ~v3 v4 = du_at_1228 v0 v1 v2 v4
du_at_1228 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_at_1228 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (" [" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_showN_1170 v2)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (" " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (coe du_tagI_1190 (coe v4))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (" " :: Data.Text.Text)
                         (coe
                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                            (d_showZ_1172 (coe d_Z_346 v0 v1 v2))
                            (coe
                               MAlonzo.Code.Data.String.Base.d__'43''43'__20
                               (" c" :: Data.Text.Text)
                               (coe
                                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                  (coe du_showN_1170 (coe du_C_348 v1 v2))
                                  ("]" :: Data.Text.Text))))))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe ("" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.pushWhy
d_pushWhy_1232 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_pushWhy_1232 v0 v1
  = coe d_go_1284 (coe v0) (coe v1) (coe (0 :: Integer)) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.C
d_C_1242 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer -> Integer
d_C_1242 ~v0 v1 = du_C_1242 v1
du_C_1242 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer -> Integer
du_C_1242 v0 = coe du_C_348 (coe v0)
-- Once.CCC.Codegen.PushCheck._._.Z
d_Z_1244 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer -> MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
d_Z_1244 v0 v1 = coe d_Z_346 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.allFrom
d_allFrom_1246 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] -> Bool
d_allFrom_1246 ~v0 ~v1 = du_allFrom_1246
du_allFrom_1246 ::
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] -> Bool
du_allFrom_1246 = coe du_allFrom_850
-- Once.CCC.Codegen.PushCheck._._.allFrom-at
d_allFrom'45'at_1248 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_allFrom'45'at_1248 = erased
-- Once.CCC.Codegen.PushCheck._._.cl
d_cl_1250 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe Integer -> Integer -> Bool
d_cl_1250 ~v0 v1 = du_cl_1250 v1
du_cl_1250 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe Integer -> Integer -> Bool
du_cl_1250 v0 = coe du_cl_370 (coe v0)
-- Once.CCC.Codegen.PushCheck._._.cl-ok
d_cl'45'ok_1252 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_cl'45'ok_1252 ~v0 v1 = du_cl'45'ok_1252 v1
du_cl'45'ok_1252 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_cl'45'ok_1252 v0 v1 v2 v3 v4 v5
  = coe du_cl'45'ok_382 (coe v0) v2
-- Once.CCC.Codegen.PushCheck._._.entryC
d_entryC_1254 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_entryC_1254 v0 v1 = coe d_entryC_408 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.fallC
d_fallC_1256 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_fallC_1256 v0 v1 = coe d_fallC_390 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.inC
d_inC_1258 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_inC_1258 v0 v1 = coe d_inC_476 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.inI
d_inI_1260 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_inI_1260 v0 v1 = coe d_inI_442 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.inS
d_inS_1262 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_inS_1262 ~v0 v1 = du_inS_1262 v1
du_inS_1262 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
du_inS_1262 v0 v1 v2 v3 = coe du_inS_678 (coe v0) v1 v2
-- Once.CCC.Codegen.PushCheck._._.jt
d_jt_1264 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_jt_1264 v0 v1 = coe d_jt_350 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.jt-ok
d_jt'45'ok_1266 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Maybe Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jt'45'ok_1266 = erased
-- Once.CCC.Codegen.PushCheck._._.jumpC
d_jumpC_1268 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
d_jumpC_1268 v0 v1 = coe d_jumpC_396 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.jumpS
d_jumpS_1270 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jumpS_1270 = erased
-- Once.CCC.Codegen.PushCheck._._.keepsC
d_keepsC_1272 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer -> Bool
d_keepsC_1272 ~v0 v1 = du_keepsC_1272 v1
du_keepsC_1272 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer -> Bool
du_keepsC_1272 v0 = coe du_keepsC_438 (coe v0)
-- Once.CCC.Codegen.PushCheck._._.okAt
d_okAt_1274 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_okAt_1274 v0 v1 = coe d_okAt_482 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.outC
d_outC_1276 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_outC_1276 v0 v1 = coe d_outC_414 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.proC
d_proC_1278 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_proC_1278 v0 v1 = coe d_proC_432 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.proI
d_proI_1280 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 -> Bool
d_proI_1280 v0 v1 = coe d_proI_420 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.proS
d_proS_1282 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_46
d_proS_1282 ~v0 v1 = du_proS_1282 v1
du_proS_1282 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_46
du_proS_1282 v0 v1 v2 v3 = coe du_proS_576 (coe v0) v1 v2
-- Once.CCC.Codegen.PushCheck._.go
d_go_1284 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_go_1284 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe ("ok" :: Data.Text.Text)
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_okAt_482 (coe v0) (coe v1) (coe v2) (coe v4))
             (coe
                d_go_1284 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                ("pc " :: Data.Text.Text)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (coe du_showN_1170 v2)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (" fails:" :: Data.Text.Text)
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (coe
                            du_yn1_1208 (coe d_fallC_390 (coe v0) (coe v1) (coe v2) (coe v4))
                            (coe ("fall" :: Data.Text.Text)))
                         (coe
                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                            (coe
                               du_yn1_1208
                               (coe
                                  d_jumpC_396 (coe v0) (coe v1) (coe v2)
                                  (coe
                                     MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_194 (coe v4)))
                               (coe ("jump" :: Data.Text.Text)))
                            (coe
                               MAlonzo.Code.Data.String.Base.d__'43''43'__20
                               (coe
                                  du_yn1_1208 (coe d_entryC_408 (coe v0) (coe v1) (coe v2) (coe v4))
                                  (coe ("entry" :: Data.Text.Text)))
                               (coe
                                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                  (coe
                                     du_yn1_1208
                                     (coe d_outC_414 (coe v0) (coe v1) (coe v2) (coe v4))
                                     (coe ("out" :: Data.Text.Text)))
                                  (coe
                                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                     (coe
                                        du_yn1_1208
                                        (coe d_proC_432 (coe v0) (coe v1) (coe v2) (coe v4))
                                        (coe ("pro" :: Data.Text.Text)))
                                     (coe
                                        MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                        (coe
                                           du_yn1_1208
                                           (coe d_inC_476 (coe v0) (coe v1) (coe v2) (coe v4))
                                           (coe ("in" :: Data.Text.Text)))
                                        (coe
                                           MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                           (" around:" :: Data.Text.Text)
                                           (d_around_1212
                                              (coe v0) (coe v1)
                                              (coe
                                                 MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v2
                                                 (4 :: Integer))
                                              (coe (8 :: Integer)))))))))))))
      _ -> MAlonzo.RTE.mazUnreachableError
