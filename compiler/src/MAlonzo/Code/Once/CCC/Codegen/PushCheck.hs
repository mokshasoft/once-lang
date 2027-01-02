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
import qualified MAlonzo.Code.Data.Irrelevant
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
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18) ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> ()
d_InI_12 = erased
-- Once.CCC.Codegen.PushCheck._.OutI
d_OutI_14 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18) ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> ()
d_OutI_14 = erased
-- Once.CCC.Codegen.PushCheck._.OwedI
d_OwedI_16 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18) ->
  (Integer -> Integer) ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> ()
d_OwedI_16 = erased
-- Once.CCC.Codegen.PushCheck._.OwedX
d_OwedX_18 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18) ->
  (Integer -> Integer) ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> ()
d_OwedX_18 = erased
-- Once.CCC.Codegen.PushCheck._.ProI
d_ProI_20 a0 a1 a2 a3 a4 a5 = ()
-- Once.CCC.Codegen.PushCheck._.PushCert
d_PushCert_22 a0 a1 = ()
-- Once.CCC.Codegen.PushCheck._.Zone
d_Zone_26 a0 = ()
-- Once.CCC.Codegen.PushCheck._.inPlain
d_inPlain_36 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_inPlain_36 ~v0 = du_inPlain_36
du_inPlain_36 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_inPlain_36
  = coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.du_inPlain_28
-- Once.CCC.Codegen.PushCheck._.pushOnly
d_pushOnly_46 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_pushOnly_46 ~v0 = du_pushOnly_46
du_pushOnly_46 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_pushOnly_46
  = coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.du_pushOnly_32
-- Once.CCC.Codegen.PushCheck._.PushCert.cred
d_cred_66 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_296 ->
  Integer -> Integer
d_cred_66 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.d_cred_316 (coe v0)
-- Once.CCC.Codegen.PushCheck._.PushCert.o-rules
d_o'45'rules_68 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_296 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_o'45'rules_68 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.d_o'45'rules_326
      (coe v0)
-- Once.CCC.Codegen.PushCheck._.PushCert.owed
d_owed_70 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_296 ->
  Integer -> Bool
d_owed_70 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.d_owed_320 (coe v0)
-- Once.CCC.Codegen.PushCheck._.PushCert.rules
d_rules_72 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_296 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ZoneRules_168
d_rules_72 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.d_rules_318 (coe v0)
-- Once.CCC.Codegen.PushCheck._.PushCert.zone
d_zone_74 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_296 ->
  Integer -> MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
d_zone_74 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.d_zone_314 (coe v0)
-- Once.CCC.Codegen.PushCheck._.fetch
d_fetch_100 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760
d_fetch_100 ~v0 = du_fetch_100
du_fetch_100 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760
du_fetch_100 = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_fetch_306
-- Once.CCC.Codegen.PushCheck._.find-label
d_find'45'label_104 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Maybe Integer
d_find'45'label_104 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
-- Once.CCC.Codegen.PushCheck.∧₁
d_'8743''8321'_110 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''8321'_110 = erased
-- Once.CCC.Codegen.PushCheck.∧₂
d_'8743''8322'_116 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''8322'_116 = erased
-- Once.CCC.Codegen.PushCheck.imp
d_imp_120 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> Bool -> Bool
d_imp_120 ~v0 v1 v2 = du_imp_120 v1 v2
du_imp_120 :: Bool -> Bool -> Bool
du_imp_120 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0) (coe v1)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
-- Once.CCC.Codegen.PushCheck.imp-e
d_imp'45'e_130 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_imp'45'e_130 = erased
-- Once.CCC.Codegen.PushCheck.not-e
d_not'45'e_136 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_not'45'e_136 = erased
-- Once.CCC.Codegen.PushCheck.t≢f
d_t'8802'f_140 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> () -> AgdaAny
d_t'8802'f_140 ~v0 ~v1 ~v2 = du_t'8802'f_140
du_t'8802'f_140 :: AgdaAny
du_t'8802'f_140 = MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.leb
d_leb_146 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_leb_146 ~v0 v1 ~v2 ~v3 = du_leb_146 v1
du_leb_146 :: Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_leb_146 v0
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''7495''8658''8804'_2854
      (coe v0)
-- Once.CCC.Codegen.PushCheck._==Z_
d__'61''61'Z__154 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d__'61''61'Z__154 ~v0 v1 v2 = du__'61''61'Z__154 v1 v2
du__'61''61'Z__154 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du__'61''61'Z__154 v0 v1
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
d_'61''61'Z'45'ok_160 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'61''61'Z'45'ok_160 = erased
-- Once.CCC.Codegen.PushCheck.isOut
d_isOut_162 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_isOut_162 ~v0 v1 = du_isOut_162 v1
du_isOut_162 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_isOut_162 v0
  = coe
      du__'61''61'Z__154 (coe v0)
      (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20)
-- Once.CCC.Codegen.PushCheck.isPro
d_isPro_164 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_isPro_164 ~v0 v1 = du_isPro_164 v1
du_isPro_164 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_isPro_164 v0
  = coe
      du__'61''61'Z__154 (coe v0)
      (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22)
-- Once.CCC.Codegen.PushCheck.isIn
d_isIn_166 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_isIn_166 ~v0 v1 = du_isIn_166 v1
du_isIn_166 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_isIn_166 v0
  = coe
      du__'61''61'Z__154 (coe v0)
      (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'in_24)
-- Once.CCC.Codegen.PushCheck.notPro
d_notPro_168 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_notPro_168 ~v0 v1 = du_notPro_168 v1
du_notPro_168 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_notPro_168 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_isPro_164 (coe v0))
-- Once.CCC.Codegen.PushCheck.notIn
d_notIn_170 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_notIn_170 ~v0 v1 = du_notIn_170 v1
du_notIn_170 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_notIn_170 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_isIn_166 (coe v0))
-- Once.CCC.Codegen.PushCheck.notIn-ok
d_notIn'45'ok_184 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_notIn'45'ok_184 ~v0 v1 ~v2 = du_notIn'45'ok_184 v1
du_notIn'45'ok_184 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_notIn'45'ok_184 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.notPro-of
d_notPro'45'of_188 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_notPro'45'of_188 = erased
-- Once.CCC.Codegen.PushCheck.isLroom
d_isLroom_190 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_isLroom_190 ~v0 v1 = du_isLroom_190 v1
du_isLroom_190 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_isLroom_190 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.PushCheck.isR0
d_isR0_192 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> Integer -> Bool
d_isR0_192 ~v0 v1 v2 = du_isR0_192 v1 v2
du_isR0_192 :: Integer -> Integer -> Bool
du_isR0_192 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         0 -> case coe v1 of
                0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v2
         _ -> coe v2)
-- Once.CCC.Codegen.PushCheck.proAhead
d_proAhead_194 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_proAhead_194 ~v0 v1 = du_proAhead_194 v1
du_proAhead_194 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_proAhead_194 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         (:) v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3784 v4
                  -> case coe v4 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_room_3730 v5 v6
                         -> case coe v5 of
                              0 -> case coe v6 of
                                     0 -> coe du_proAhead_194 (coe v3)
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> MAlonzo.RTE.mazUnreachableError
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v4
                  -> case coe v4 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v5
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.PushCheck.pushesOn
d_pushesOn_198 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_pushesOn_198 ~v0 v1 = du_pushesOn_198 v1
du_pushesOn_198 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_pushesOn_198 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v1 v2
        -> let v3 = coe du_pushesOn_198 (coe v2) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v4
                  -> case coe v4 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v5 v6
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3688 v5
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3692 v5 v6
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       _ -> coe v3
                _ -> coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.walkAhead
d_walkAhead_202 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_walkAhead_202 ~v0 v1 = du_walkAhead_202 v1
du_walkAhead_202 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_walkAhead_202 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         (:) v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3784 v4
                  -> case coe v4 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_room_3730 v5 v6
                         -> case coe v5 of
                              0 -> case coe v6 of
                                     0 -> coe du_pushesOn_198 (coe v3)
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.PushCheck.opens
d_opens_206 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_opens_206 ~v0 v1 = du_opens_206 v1
du_opens_206 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_opens_206 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v0 of
         (:) v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3784 v4
                  -> case coe v4 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_room_3730 v5 v6
                         -> case coe v5 of
                              0 -> case coe v6 of
                                     0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> MAlonzo.RTE.mazUnreachableError
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v4
                  -> case coe v4 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v5
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.PushCheck.zoneHere
d_zoneHere_208 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
d_zoneHere_208 ~v0 v1 v2 v3 = du_zoneHere_208 v1 v2 v3
du_zoneHere_208 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
du_zoneHere_208 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v3
        -> case coe v3 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe
                       MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                       (coe du_proAhead_194 (coe v2)) (coe du_walkAhead_202 (coe v2)))
                    (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22)
                    (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20)
             _ -> coe v0
      _ -> coe v0
-- Once.CCC.Codegen.PushCheck.zoneNext
d_zoneNext_214 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
d_zoneNext_214 ~v0 v1 v2 v3 = du_zoneNext_214 v1 v2 v3
du_zoneNext_214 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
du_zoneNext_214 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3784 v3
               -> case coe v3 of
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_room_3730 v4 v5
                      -> case coe v4 of
                           0 -> case coe v5 of
                                  0 -> coe
                                         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                         (coe du_opens_206 (coe v2))
                                         (coe
                                            MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'in_24)
                                         (coe v0)
                                  _ -> coe v0
                           _ -> coe v0
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v3
               -> case coe v3 of
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v4
                      -> coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'in_24
                    _ -> coe v0
             _ -> coe v0
      _ -> coe v0
-- Once.CCC.Codegen.PushCheck.zones
d_zones_220 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18]
d_zones_220 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             du_zs_232 (coe v0) (coe du_zoneHere_208 (coe v1) (coe v3) (coe v4))
             (coe v3) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck._.zs
d_zs_232 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18]
d_zs_232 v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_zs_232 v0 v4 v5 v6
du_zs_232 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18]
du_zs_232 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
      (coe
         d_zones_220 (coe v0)
         (coe du_zoneNext_214 (coe v1) (coe v2) (coe v3)) (coe v3))
-- Once.CCC.Codegen.PushCheck.Lbls
d_Lbls_240 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 -> ()
d_Lbls_240 = erased
-- Once.CCC.Codegen.PushCheck.look
d_look_242 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer
d_look_242 ~v0 v1 v2 = du_look_242 v1 v2
du_look_242 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer
du_look_242 v0 v1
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
                    (coe v5) (coe du_look_242 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.credStep
d_credStep_252 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  Integer
d_credStep_252 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3772 v4 v5 v6
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
             (coe
                MAlonzo.Code.Once.CCC.Codegen.StackDepth.du_sigop'45'need_70
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'rooms_182 (coe v0))
                (coe v6))
             (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3672 v5
               -> coe du_look_242 (coe v1) (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3674 v5
               -> coe
                    MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                    (coe du_look_242 (coe v1) (coe v5)) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3676 v5 v6 v7
               -> coe
                    MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                    (coe du_look_242 (coe v1) (coe v7)) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v5 v6
               -> coe v6
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3680 v5
               -> coe (0 :: Integer)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3688 v5
               -> coe (0 :: Integer)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3690 v5
               -> coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v2 (1 :: Integer)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3692 v5 v6
               -> coe (0 :: Integer)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3694 v5
               -> coe addInt (coe (1 :: Integer)) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3696 v5
               -> coe
                    MAlonzo.Code.Data.Nat.Base.d__'8852'__208 (coe (1 :: Integer))
                    (coe v2)
             _ -> coe v2
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v5
               -> coe (0 :: Integer)
             _ -> coe v2
      _ -> coe v2
-- Once.CCC.Codegen.PushCheck.addL
d_addL_316 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_addL_316 ~v0 v1 v2 v3 = du_addL_316 v1 v2 v3
du_addL_316 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_addL_316 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v3
        -> case coe v3 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3670 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v1))
                    (coe v0)
             _ -> coe v0
      _ -> coe v0
-- Once.CCC.Codegen.PushCheck.Back
d_Back_326 a0 = ()
data T_Back_326
  = C_back_340 [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] Integer
               [Integer]
-- Once.CCC.Codegen.PushCheck.Back.lbls
d_lbls_334 ::
  T_Back_326 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_lbls_334 v0
  = case coe v0 of
      C_back_340 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.Back.top
d_top_336 :: T_Back_326 -> Integer
d_top_336 v0
  = case coe v0 of
      C_back_340 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.Back.tbl
d_tbl_338 :: T_Back_326 -> [Integer]
d_tbl_338 v0
  = case coe v0 of
      C_back_340 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.backStep
d_backStep_342 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  T_Back_326 -> T_Back_326
d_backStep_342 v0 v1 v2
  = case coe v2 of
      C_back_340 v3 v4 v5
        -> coe
             du_at_356 (coe v1) (coe v3) (coe v5)
             (coe d_credStep_252 (coe v0) (coe v3) (coe v4) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck._.at
d_at_356 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> [Integer] -> Integer -> T_Back_326
d_at_356 ~v0 v1 v2 ~v3 v4 v5 = du_at_356 v1 v2 v4 v5
du_at_356 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [Integer] -> Integer -> T_Back_326
du_at_356 v0 v1 v2 v3
  = coe
      C_back_340 (coe du_addL_316 (coe v1) (coe v3) (coe v0)) (coe v3)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3) (coe v2))
-- Once.CCC.Codegen.PushCheck.creds
d_creds_360 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Back_326
d_creds_360 v0 v1
  = case coe v1 of
      [] -> coe C_back_340 (coe v1) (coe (0 :: Integer)) (coe v1)
      (:) v2 v3
        -> coe
             d_backStep_342 (coe v0) (coe v2)
             (coe d_creds_360 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.LblsB
d_LblsB_366 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 -> ()
d_LblsB_366 = erased
-- Once.CCC.Codegen.PushCheck.lookB
d_lookB_368 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Bool
d_lookB_368 ~v0 v1 v2 = du_lookB_368 v1 v2
du_lookB_368 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Bool
du_lookB_368 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                    (coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7477'__58 (coe v4)
                          (coe v1))
                       (coe v5))
                    (coe du_lookB_368 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.owedNext
d_owedNext_378 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedNext_378 ~v0 v1 v2 = du_owedNext_378 v1 v2
du_owedNext_378 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_owedNext_378 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v2
        -> case coe v2 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3672 v3
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3680 v3
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> coe v0
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v2
        -> case coe v2 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v3 v4
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_922
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> coe v0
      _ -> coe v0
-- Once.CCC.Codegen.PushCheck.owedHere
d_owedHere_382 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedHere_382 ~v0 v1 v2 v3 = du_owedHere_382 v1 v2 v3
du_owedHere_382 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_owedHere_382 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v3
        -> case coe v3 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3670 v4
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8744'__30 (coe v1)
                    (coe du_lookB_368 (coe v0) (coe v4))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v4 v5
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> coe v1
      _ -> coe v1
-- Once.CCC.Codegen.PushCheck.owedJump
d_owedJump_396 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_owedJump_396 ~v0 v1 v2 v3 = du_owedJump_396 v1 v2 v3
du_owedJump_396 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_owedJump_396 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v3
        -> case coe v3 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3672 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v0))
                    (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3674 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v0))
                    (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3676 v4 v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6) (coe v0))
                    (coe v2)
             _ -> coe v2
      _ -> coe v2
-- Once.CCC.Codegen.PushCheck.Fwd
d_Fwd_420 a0 = ()
data T_Fwd_420
  = C_fwd_430 [Bool] [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
-- Once.CCC.Codegen.PushCheck.Fwd.tblO
d_tblO_426 :: T_Fwd_420 -> [Bool]
d_tblO_426 v0
  = case coe v0 of
      C_fwd_430 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.Fwd.jmps
d_jmps_428 :: T_Fwd_420 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_jmps_428 v0
  = case coe v0 of
      C_fwd_430 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.owedPass
d_owedPass_432 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Fwd_420
d_owedPass_432 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe C_fwd_430 (coe v3) (coe v3)
      (:) v4 v5
        -> coe
             du_at_450 (coe v0) (coe v1) (coe v4) (coe v5)
             (coe du_owedHere_382 (coe v1) (coe v2) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck._.at
d_at_450 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Bool -> T_Fwd_420
d_at_450 v0 v1 ~v2 v3 v4 v5 = du_at_450 v0 v1 v3 v4 v5
du_at_450 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Bool -> T_Fwd_420
du_at_450 v0 v1 v2 v3 v4
  = coe
      C_fwd_430
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
         (coe
            d_tblO_426
            (coe
               d_owedPass_432 (coe v0) (coe v1)
               (coe du_owedNext_378 (coe v4) (coe v2)) (coe v3))))
      (coe
         du_owedJump_396 (coe v4) (coe v2)
         (coe
            d_jmps_428
            (coe
               d_owedPass_432 (coe v0) (coe v1)
               (coe du_owedNext_378 (coe v4) (coe v2)) (coe v3))))
-- Once.CCC.Codegen.PushCheck.owedIter
d_owedIter_456 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [Bool]
d_owedIter_456 v0 v1 v2 v3
  = case coe v1 of
      0 -> coe
             d_tblO_426
             (coe
                d_owedPass_432 (coe v0) (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v3))
      _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                d_owedIter_456 (coe v0) (coe v4)
                (coe
                   d_jmps_428
                   (coe
                      d_owedPass_432 (coe v0) (coe v2)
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v3)))
                (coe v3))
-- Once.CCC.Codegen.PushCheck.nLabels
d_nLabels_468 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer
d_nLabels_468 ~v0 v1 = du_nLabels_468 v1
du_nLabels_468 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer
du_nLabels_468 v0
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v1 v2
        -> let v3 = coe du_nLabels_468 (coe v2) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v4
                  -> case coe v4 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3670 v5
                         -> coe addInt (coe (1 :: Integer)) (coe du_nLabels_468 (coe v2))
                       _ -> coe v3
                _ -> coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.lookupD
d_lookupD_476 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () -> AgdaAny -> [AgdaAny] -> Integer -> AgdaAny
d_lookupD_476 ~v0 ~v1 v2 v3 v4 = du_lookupD_476 v2 v3 v4
du_lookupD_476 :: AgdaAny -> [AgdaAny] -> Integer -> AgdaAny
du_lookupD_476 v0 v1 v2
  = case coe v1 of
      [] -> coe v0
      (:) v3 v4
        -> case coe v2 of
             0 -> coe v3
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe (coe du_lookupD_476 (coe v0) (coe v4) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.Z
d_Z_494 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
d_Z_494 v0 v1
  = coe
      du_lookupD_476
      (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20)
      (coe
         d_zones_220 (coe v0)
         (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20)
         (coe v1))
-- Once.CCC.Codegen.PushCheck.At.C
d_C_496 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> Integer
d_C_496 v0 v1
  = coe
      du_lookupD_476 (coe (0 :: Integer))
      (coe d_tbl_338 (coe d_creds_360 (coe v0) (coe v1)))
-- Once.CCC.Codegen.PushCheck.At.O
d_O_498 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> Bool
d_O_498 v0 v1
  = coe
      du_lookupD_476 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      (coe
         d_owedIter_456 (coe v0) (coe du_nLabels_468 (coe v1))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v1))
-- Once.CCC.Codegen.PushCheck.At.jt
d_jt_500 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_jt_500 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe du__'61''61'Z__154 (coe d_Z_494 v0 v1 v4) (coe v3)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.jt-ok
d_jt'45'ok_512 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jt'45'ok_512 = erased
-- Once.CCC.Codegen.PushCheck.At.cl
d_cl_520 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer -> Integer -> Bool
d_cl_520 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
             (coe d_C_496 v0 v1 v4) (coe v3)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.cl-ok
d_cl'45'ok_532 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_cl'45'ok_532 v0 v1 ~v2 v3 ~v4 ~v5 ~v6 = du_cl'45'ok_532 v0 v1 v3
du_cl'45'ok_532 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_cl'45'ok_532 v0 v1 v2 = coe du_leb_146 (coe d_C_496 v0 v1 v2)
-- Once.CCC.Codegen.PushCheck.At.fallC
d_fallC_540 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_fallC_540 v0 v1 v2 v3
  = coe
      du_imp_120
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_falls'45'k_256
            (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_194 (coe v3)))
         (coe du_notPro_168 (coe d_Z_494 v0 v1 v2)))
      (coe
         du__'61''61'Z__154
         (coe d_Z_494 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
         (coe d_Z_494 v0 v1 v2))
-- Once.CCC.Codegen.PushCheck.At.jumpC
d_jumpC_546 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
d_jumpC_546 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'jump_154 v5
           -> coe
                d_jt_500 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                   (coe v1) (coe v5))
                (coe d_Z_494 v0 v1 v2)
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'branch_156 v5
           -> coe
                d_jt_500 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                   (coe v1) (coe v5))
                (coe d_Z_494 v0 v1 v2)
         _ -> coe v4)
-- Once.CCC.Codegen.PushCheck.At.entryC
d_entryC_558 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_entryC_558 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v6 v7
                  -> coe du_notIn_170 (coe d_Z_494 v0 v1 v2)
                _ -> coe v4
         _ -> coe v4)
-- Once.CCC.Codegen.PushCheck.At.outC
d_outC_564 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_outC_564 v0 v1 v2 v3
  = coe
      du_imp_120 (coe du_isOut_162 (coe d_Z_494 v0 v1 v2))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_isLroom_190 (coe v3)))
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe
               MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.du_pushOnly_32
               (coe v3))))
-- Once.CCC.Codegen.PushCheck.At.proI
d_proI_570 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_proI_570 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v6 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          du__'61''61'Z__154
                          (coe d_Z_494 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
                          (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                             (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
                             (coe (0 :: Integer)))
                          (coe
                             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v7)
                             (coe d_C_496 v0 v1 v2)))
                _ -> coe v4
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3784 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_room_3730 v6 v7
                  -> case coe v6 of
                       0 -> case coe v7 of
                              0 -> coe
                                     MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                                     (coe
                                        MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                        (coe
                                           du__'61''61'Z__154
                                           (coe
                                              d_Z_494 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
                                           (coe
                                              MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22))
                                        (coe
                                           MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                                           (coe
                                              d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
                                           (coe (0 :: Integer))))
                                     (coe
                                        MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                        (coe
                                           du__'61''61'Z__154
                                           (coe
                                              d_Z_494 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
                                           (coe
                                              MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'in_24))
                                        (coe
                                           MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                                           (coe
                                              d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
                                           (coe (0 :: Integer))))
                              _ -> coe v4
                       _ -> coe v4
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v6
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          du__'61''61'Z__154
                          (coe d_Z_494 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
                          (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'in_24))
                       (coe
                          MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                          (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
                          (coe v6))
                _ -> coe v4
         _ -> coe v4)
-- Once.CCC.Codegen.PushCheck.At.proC
d_proC_584 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_proC_584 v0 v1 v2 v3
  = coe
      du_imp_120 (coe du_isPro_164 (coe d_Z_494 v0 v1 v2))
      (coe d_proI_570 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.CCC.Codegen.PushCheck.At.keepsC
d_keepsC_590 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> Bool
d_keepsC_590 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
      (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
      (coe d_C_496 v0 v1 v2)
-- Once.CCC.Codegen.PushCheck.At.inI
d_inI_594 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_inI_594 v0 v1 v2 v3
  = let v4
          = MAlonzo.Code.Data.Bool.Base.d__'8743'__24
              (coe
                 MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.du_inPlain_28 (coe v3))
              (coe d_keepsC_590 (coe v0) (coe v1) (coe v2)) in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3772 v5 v6 v7
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                   (coe
                      MAlonzo.Code.Once.CCC.Codegen.StackDepth.du_sigop'45'need_70
                      (coe
                         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'rooms_182 (coe v0))
                      (coe v7))
                   (coe d_C_496 v0 v1 v2))
                (coe d_keepsC_590 (coe v0) (coe v1) (coe v2))
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3672 v6
                  -> coe
                       d_cl_520 (coe v0) (coe v1)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                          (coe v1) (coe v6))
                       (coe d_C_496 v0 v1 v2)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3674 v6
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          d_cl_520 (coe v0) (coe v1)
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                             (coe v1) (coe v6))
                          (coe d_C_496 v0 v1 v2))
                       (coe d_keepsC_590 (coe v0) (coe v1) (coe v2))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3676 v6 v7 v8
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          d_cl_520 (coe v0) (coe v1)
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                             (coe v1) (coe v8))
                          (coe d_C_496 v0 v1 v2))
                       (coe d_keepsC_590 (coe v0) (coe v1) (coe v2))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3680 v6
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3688 v6
                  -> coe
                       MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                       (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
                       (coe (0 :: Integer))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3690 v6
                  -> coe
                       MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                       (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
                       (coe addInt (coe (1 :: Integer)) (coe d_C_496 v0 v1 v2))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3692 v6 v7
                  -> coe
                       MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                       (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
                       (coe (0 :: Integer))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3694 v6
                  -> coe
                       MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                       (coe
                          addInt (coe (1 :: Integer))
                          (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2))))
                       (coe d_C_496 v0 v1 v2)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3696 v6
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe (1 :: Integer))
                          (coe d_C_496 v0 v1 v2))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe d_keepsC_590 (coe v0) (coe v1) (coe v2))
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                             (coe
                                d_jt_500 (coe v0) (coe v1)
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'fn_300 (coe v0)
                                   (coe v1) (coe v6))
                                (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22))
                             (coe
                                d_cl_520 (coe v0) (coe v1)
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'fn_300 (coe v0)
                                   (coe v1) (coe v6))
                                (coe (0 :: Integer)))))
                _ -> coe v4
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3784 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_room_3730 v6 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe du_isR0_192 (coe v6) (coe v7))
                       (coe d_keepsC_590 (coe v0) (coe v1) (coe v2))
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v6 v7
                  -> coe
                       MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                       (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
                       (coe (0 :: Integer))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_922
                  -> coe d_keepsC_590 (coe v0) (coe v1) (coe v2)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v6
                  -> coe
                       MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                       (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2))) (coe v6)
                _ -> coe v4
         _ -> coe v4)
-- Once.CCC.Codegen.PushCheck.At.inC
d_inC_644 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_inC_644 v0 v1 v2 v3
  = coe
      du_imp_120 (coe du_isIn_166 (coe d_Z_494 v0 v1 v2))
      (coe d_inI_594 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.CCC.Codegen.PushCheck.At.ot
d_ot_650 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer -> Bool -> Bool
d_ot_650 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe du_imp_120 (coe v3) (coe d_O_498 v0 v1 v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.ot-ok
d_ot'45'ok_662 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer ->
  Integer ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ot'45'ok_662 = erased
-- Once.CCC.Codegen.PushCheck.At.owedX
d_owedX_672 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedX_672 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3680 v6
                  -> coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe d_O_498 v0 v1 v2)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3696 v6
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          d_ot_650 (coe v0) (coe v1)
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'fn_300 (coe v0)
                             (coe v1) (coe v6))
                          (coe d_O_498 v0 v1 v2))
                       (coe
                          du_imp_120
                          (coe
                             MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.du_anyBump_36 (coe v1))
                          (coe
                             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                             (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
                             (coe (0 :: Integer))))
                _ -> coe v4
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v6 v7
                  -> coe d_O_498 v0 v1 (addInt (coe (1 :: Integer)) (coe v2))
                _ -> coe v4
         _ -> coe v4)
-- Once.CCC.Codegen.PushCheck.At.owedJ
d_owedJ_684 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
d_owedJ_684 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v3 of
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'jump_154 v5
           -> coe
                d_ot_650 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                   (coe v1) (coe v5))
                (coe d_O_498 v0 v1 v2)
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'branch_156 v5
           -> coe
                d_ot_650 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                   (coe v1) (coe v5))
                (coe d_O_498 v0 v1 v2)
         _ -> coe v4)
-- Once.CCC.Codegen.PushCheck.At.owedI
d_owedI_696 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedI_696 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_imp_120
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_falls'45'k_256
               (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_194 (coe v3)))
            (coe
               MAlonzo.Code.Data.Bool.Base.d_not_22
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.du_clears_256
                  (coe v3))))
         (coe
            du_imp_120 (coe d_O_498 v0 v1 v2)
            (coe d_O_498 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            d_owedJ_684 (coe v0) (coe v1) (coe v2)
            (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_194 (coe v3)))
         (coe d_owedX_672 (coe v0) (coe v1) (coe v2) (coe v3)))
-- Once.CCC.Codegen.PushCheck.At.owedC
d_owedC_702 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedC_702 v0 v1 v2 v3
  = coe
      du_imp_120
      (coe
         MAlonzo.Code.Data.Bool.Base.d_not_22
         (coe du_isOut_162 (coe d_Z_494 v0 v1 v2)))
      (coe d_owedI_696 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.CCC.Codegen.PushCheck.At.okAt0
d_okAt0_708 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_okAt0_708 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe d_fallC_540 (coe v0) (coe v1) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            d_jumpC_546 (coe v0) (coe v1) (coe v2)
            (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_194 (coe v3)))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe d_entryC_558 (coe v0) (coe v1) (coe v2) (coe v3))
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8743'__24
               (coe d_outC_564 (coe v0) (coe v1) (coe v2) (coe v3))
               (coe
                  MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                  (coe d_proC_584 (coe v0) (coe v1) (coe v2) (coe v3))
                  (coe d_inC_644 (coe v0) (coe v1) (coe v2) (coe v3))))))
-- Once.CCC.Codegen.PushCheck.At.okAt
d_okAt_714 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_okAt_714 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe d_okAt0_708 (coe v0) (coe v1) (coe v2) (coe v3))
      (coe d_owedC_702 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.CCC.Codegen.PushCheck.At.jumpS
d_jumpS_728 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jumpS_728 = erased
-- Once.CCC.Codegen.PushCheck.At.proS
d_proS_808 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_74
d_proS_808 v0 v1 v2 v3 ~v4 = du_proS_808 v0 v1 v2 v3
du_proS_808 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_74
du_proS_808 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v5 v6
               -> coe
                    MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_pro'45'entry_82
                    (coe du_leb_146 (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3784 v4
        -> coe
             seq (coe v4)
             (coe
                du_or_828
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      du__'61''61'Z__154
                      (coe d_Z_494 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
                      (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22))
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                      (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
                      (coe (0 :: Integer)))))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v4
        -> coe
             seq (coe v4)
             (coe
                MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_pro'45'lroom_88
                (coe
                   du_leb_146
                   (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At._.or
d_or_828 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_74
d_or_828 ~v0 ~v1 ~v2 ~v3 v4 ~v5 = du_or_828 v4
du_or_828 ::
  Bool -> MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_74
du_or_828 v0
  = if coe v0
      then coe
             MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_pro'45'room_84
      else coe
             MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_pro'45'open_90
-- Once.CCC.Codegen.PushCheck.At._._.h′
d_h'8242'_838 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_h'8242'_838 = erased
-- Once.CCC.Codegen.PushCheck.At.plain
d_plain_914 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_plain_914 v0 v1 v2 ~v3 ~v4 = du_plain_914 v0 v1 v2
du_plain_914 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_plain_914 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
      (coe
         du_leb_146
         (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2))))
-- Once.CCC.Codegen.PushCheck.At.r0-ok
d_r0'45'ok_926 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r0'45'ok_926 = erased
-- Once.CCC.Codegen.PushCheck.At.inS
d_inS_932 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_inS_932 v0 v1 v2 v3 ~v4 = du_inS_932 v0 v1 v2 v3
du_inS_932 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  AgdaAny
du_inS_932 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3762 v4 v5
        -> coe du_plain_914 (coe v0) (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3764 v4 v5
        -> coe du_plain_914 (coe v0) (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3766
        -> coe du_plain_914 (coe v0) (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3772 v4 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_leb_146
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.StackDepth.du_sigop'45'need_70
                   (coe
                      MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'rooms_182 (coe v0))
                   (coe v6)))
             (coe
                du_leb_146
                (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2))))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3774
        -> coe du_plain_914 (coe v0) (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3776 v4 v5
        -> coe du_plain_914 (coe v0) (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3778 v4
        -> coe du_plain_914 (coe v0) (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3670 v5
               -> coe du_plain_914 (coe v0) (coe v1) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3672 v5
               -> coe (\ v6 v7 -> coe du_cl'45'ok_532 (coe v0) (coe v1) (coe v6))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3674 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe (\ v6 v7 -> coe du_cl'45'ok_532 (coe v0) (coe v1) (coe v6)))
                    (coe
                       du_leb_146
                       (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2))))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3676 v5 v6 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe (\ v8 v9 -> coe du_cl'45'ok_532 (coe v0) (coe v1) (coe v8)))
                    (coe
                       du_leb_146
                       (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2))))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v5 v6
               -> coe du_plain_914 (coe v0) (coe v1) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3680 v5
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3682 v5
               -> coe du_plain_914 (coe v0) (coe v1) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3684 v5 v6
               -> coe du_plain_914 (coe v0) (coe v1) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3686
               -> coe du_plain_914 (coe v0) (coe v1) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3688 v5 -> erased
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3690 v5
               -> coe
                    du_leb_146
                    (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3692 v5 v6
               -> erased
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3694 v5
               -> coe
                    du_leb_146
                    (coe
                       addInt (coe (1 :: Integer))
                       (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2))))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3696 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe du_leb_146 (coe (1 :: Integer)))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          du_leb_146
                          (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2))))
                       (coe
                          (\ v6 v7 ->
                             coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3782 v4
        -> coe du_plain_914 (coe v0) (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3784 v4
        -> coe
             seq (coe v4)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                (coe
                   du_leb_146
                   (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3786 v4 v5 v6
        -> coe du_plain_914 (coe v0) (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_914 v5 v6
               -> coe du_plain_914 (coe v0) (coe v1) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'give_916 v5 v6
               -> coe du_plain_914 (coe v0) (coe v1) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_918 v5 v6
               -> coe du_plain_914 (coe v0) (coe v1) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v5 v6
               -> erased
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_922
               -> coe
                    du_leb_146
                    (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v5
               -> coe
                    du_leb_146
                    (coe d_C_496 v0 v1 (addInt (coe (1 :: Integer)) (coe v2)))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'link_926 v5 v6
               -> coe du_plain_914 (coe v0) (coe v1) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'next_928 v5 v6
               -> coe du_plain_914 (coe v0) (coe v1) (coe v2)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.owedJS
d_owedJS_1162 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_owedJS_1162 = erased
-- Once.CCC.Codegen.PushCheck.At.owedXS
d_owedXS_1188 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_owedXS_1188 ~v0 ~v1 ~v2 v3 v4 = du_owedXS_1188 v3 v4
du_owedXS_1188 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
du_owedXS_1188 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3762 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3764 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3766
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3772 v2 v3 v4
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3774
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3776 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3778 v2
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v2
        -> case coe v2 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3670 v3
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3672 v3
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3674 v3
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3676 v3 v4 v5
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v3 v4
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3680 v3 -> erased
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3682 v3
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3684 v3 v4
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3686
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3688 v3
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3690 v3
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3692 v3 v4
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3694 v3
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3696 v3
               -> coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3782 v2
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3784 v2
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3786 v2 v3 v4
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v2
        -> case coe v2 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_914 v3 v4
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'give_916 v3 v4
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_918 v3 v4
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v3 v4
               -> coe v1
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_922
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v3
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'link_926 v3 v4
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'next_928 v3 v4
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.owedS
d_owedS_1272 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_owedS_1272 ~v0 ~v1 ~v2 v3 ~v4 = du_owedS_1272 v3
du_owedS_1272 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_owedS_1272 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
         (coe du_owedXS_1188 (coe v0) erased))
-- Once.CCC.Codegen.PushCheck.At._.∧-intro
d_'8743''45'intro_1288 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'intro_1288 = erased
-- Once.CCC.Codegen.PushCheck.At._.not-f
d_not'45'f_1292 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_not'45'f_1292 = erased
-- Once.CCC.Codegen.PushCheck.At.allFrom
d_allFrom_1298 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_allFrom_1298 ~v0 ~v1 v2 v3 v4 = du_allFrom_1298 v2 v3 v4
du_allFrom_1298 ::
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_allFrom_1298 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24 (coe v0 v1 v3)
             (coe
                du_allFrom_1298 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.allFrom-at
d_allFrom'45'at_1322 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_allFrom'45'at_1322 = erased
-- Once.CCC.Codegen.PushCheck.pushOK?
d_pushOK'63'_1366 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_pushOK'63'_1366 v0 v1
  = coe
      du_allFrom_1298 (coe d_okAt_714 (coe v0) (coe v1))
      (coe (0 :: Integer)) (coe v1)
-- Once.CCC.Codegen.PushCheck.pushCert
d_pushCert_1372 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_296
d_pushCert_1372 v0 v1 ~v2 = du_pushCert_1372 v0 v1
du_pushCert_1372 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_296
du_pushCert_1372 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_constructor_328
      (coe d_Z_494 (coe v0) (coe v1)) (coe d_C_496 (coe v0) (coe v1))
      (coe
         MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_constructor_254
         (\ v2 v3 v4 v5 -> coe du_notIn'45'ok_184 (coe d_Z_494 v0 v1 v2))
         (\ v2 v3 v4 v5 -> coe du_out'45'i_1594)
         (\ v2 v3 v4 v5 ->
            coe du_proS_808 (coe v0) (coe v1) (coe v2) (coe v3))
         (\ v2 v3 v4 v5 ->
            coe du_inS_932 (coe v0) (coe v1) (coe v2) (coe v3)))
      (coe d_O_498 (coe v0) (coe v1))
      (coe (\ v2 v3 v4 v5 -> coe du_owedS_1272 (coe v3)))
-- Once.CCC.Codegen.PushCheck._._.C
d_C_1384 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> Integer
d_C_1384 v0 v1 ~v2 = du_C_1384 v0 v1
du_C_1384 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> Integer
du_C_1384 v0 v1 = coe d_C_496 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.O
d_O_1386 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer -> Bool
d_O_1386 v0 v1 ~v2 = du_O_1386 v0 v1
du_O_1386 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> Bool
du_O_1386 v0 v1 = coe d_O_498 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.Z
d_Z_1388 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
d_Z_1388 v0 v1 ~v2 = du_Z_1388 v0 v1
du_Z_1388 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
du_Z_1388 v0 v1 = coe d_Z_494 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.allFrom
d_allFrom_1390 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_allFrom_1390 ~v0 ~v1 ~v2 = du_allFrom_1390
du_allFrom_1390 ::
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_allFrom_1390 = coe du_allFrom_1298
-- Once.CCC.Codegen.PushCheck._._.allFrom-at
d_allFrom'45'at_1392 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_allFrom'45'at_1392 = erased
-- Once.CCC.Codegen.PushCheck._._.cl
d_cl_1394 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer -> Integer -> Bool
d_cl_1394 v0 v1 ~v2 = du_cl_1394 v0 v1
du_cl_1394 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer -> Integer -> Bool
du_cl_1394 v0 v1 = coe d_cl_520 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.cl-ok
d_cl'45'ok_1396 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_cl'45'ok_1396 v0 v1 ~v2 = du_cl'45'ok_1396 v0 v1
du_cl'45'ok_1396 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_cl'45'ok_1396 v0 v1 v2 v3 v4 v5 v6
  = coe du_cl'45'ok_532 (coe v0) (coe v1) v3
-- Once.CCC.Codegen.PushCheck._._.entryC
d_entryC_1398 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_entryC_1398 v0 v1 ~v2 = du_entryC_1398 v0 v1
du_entryC_1398 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_entryC_1398 v0 v1 = coe d_entryC_558 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.fallC
d_fallC_1400 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_fallC_1400 v0 v1 ~v2 = du_fallC_1400 v0 v1
du_fallC_1400 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_fallC_1400 v0 v1 = coe d_fallC_540 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.inC
d_inC_1402 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_inC_1402 v0 v1 ~v2 = du_inC_1402 v0 v1
du_inC_1402 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_inC_1402 v0 v1 = coe d_inC_644 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.inI
d_inI_1404 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_inI_1404 v0 v1 ~v2 = du_inI_1404 v0 v1
du_inI_1404 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_inI_1404 v0 v1 = coe d_inI_594 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.inS
d_inS_1406 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_inS_1406 v0 v1 ~v2 = du_inS_1406 v0 v1
du_inS_1406 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
du_inS_1406 v0 v1 v2 v3 v4 = coe du_inS_932 (coe v0) (coe v1) v2 v3
-- Once.CCC.Codegen.PushCheck._._.jt
d_jt_1408 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_jt_1408 v0 v1 ~v2 = du_jt_1408 v0 v1
du_jt_1408 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_jt_1408 v0 v1 = coe d_jt_500 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.jt-ok
d_jt'45'ok_1410 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jt'45'ok_1410 = erased
-- Once.CCC.Codegen.PushCheck._._.jumpC
d_jumpC_1412 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
d_jumpC_1412 v0 v1 ~v2 = du_jumpC_1412 v0 v1
du_jumpC_1412 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
du_jumpC_1412 v0 v1 = coe d_jumpC_546 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.jumpS
d_jumpS_1414 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jumpS_1414 = erased
-- Once.CCC.Codegen.PushCheck._._.keepsC
d_keepsC_1416 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer -> Bool
d_keepsC_1416 v0 v1 ~v2 = du_keepsC_1416 v0 v1
du_keepsC_1416 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> Bool
du_keepsC_1416 v0 v1 = coe d_keepsC_590 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.okAt
d_okAt_1418 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_okAt_1418 v0 v1 ~v2 = du_okAt_1418 v0 v1
du_okAt_1418 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_okAt_1418 v0 v1 = coe d_okAt_714 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.okAt0
d_okAt0_1420 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_okAt0_1420 v0 v1 ~v2 = du_okAt0_1420 v0 v1
du_okAt0_1420 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_okAt0_1420 v0 v1 = coe d_okAt0_708 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.ot
d_ot_1422 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer -> Bool -> Bool
d_ot_1422 v0 v1 ~v2 = du_ot_1422 v0 v1
du_ot_1422 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer -> Bool -> Bool
du_ot_1422 v0 v1 = coe d_ot_650 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.ot-ok
d_ot'45'ok_1424 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer ->
  Integer ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ot'45'ok_1424 = erased
-- Once.CCC.Codegen.PushCheck._._.outC
d_outC_1426 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_outC_1426 v0 v1 ~v2 = du_outC_1426 v0 v1
du_outC_1426 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_outC_1426 v0 v1 = coe d_outC_564 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.owedC
d_owedC_1428 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedC_1428 v0 v1 ~v2 = du_owedC_1428 v0 v1
du_owedC_1428 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_owedC_1428 v0 v1 = coe d_owedC_702 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.owedI
d_owedI_1430 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedI_1430 v0 v1 ~v2 = du_owedI_1430 v0 v1
du_owedI_1430 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_owedI_1430 v0 v1 = coe d_owedI_696 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.owedJ
d_owedJ_1432 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
d_owedJ_1432 v0 v1 ~v2 = du_owedJ_1432 v0 v1
du_owedJ_1432 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
du_owedJ_1432 v0 v1 = coe d_owedJ_684 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.owedJS
d_owedJS_1434 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_owedJS_1434 = erased
-- Once.CCC.Codegen.PushCheck._._.owedS
d_owedS_1436 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_owedS_1436 ~v0 ~v1 ~v2 = du_owedS_1436
du_owedS_1436 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_owedS_1436 v0 v1 v2 = coe du_owedS_1272 v1
-- Once.CCC.Codegen.PushCheck._._.owedX
d_owedX_1438 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedX_1438 v0 v1 ~v2 = du_owedX_1438 v0 v1
du_owedX_1438 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_owedX_1438 v0 v1 = coe d_owedX_672 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.owedXS
d_owedXS_1440 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_owedXS_1440 ~v0 ~v1 ~v2 = du_owedXS_1440
du_owedXS_1440 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
du_owedXS_1440 v0 v1 v2 = coe du_owedXS_1188 v1 v2
-- Once.CCC.Codegen.PushCheck._._.proC
d_proC_1442 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_proC_1442 v0 v1 ~v2 = du_proC_1442 v0 v1
du_proC_1442 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_proC_1442 v0 v1 = coe d_proC_584 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.proI
d_proI_1444 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_proI_1444 v0 v1 ~v2 = du_proI_1444 v0 v1
du_proI_1444 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_proI_1444 v0 v1 = coe d_proI_570 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.proS
d_proS_1446 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_74
d_proS_1446 v0 v1 ~v2 = du_proS_1446 v0 v1
du_proS_1446 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_74
du_proS_1446 v0 v1 v2 v3 v4
  = coe du_proS_808 (coe v0) (coe v1) v2 v3
-- Once.CCC.Codegen.PushCheck._.at′
d_at'8242'_1452 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_at'8242'_1452 = erased
-- Once.CCC.Codegen.PushCheck._.at
d_at_1464 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_at_1464 = erased
-- Once.CCC.Codegen.PushCheck._.ow
d_ow_1476 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ow_1476 = erased
-- Once.CCC.Codegen.PushCheck._.not-out
d_not'45'out_1486 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_not'45'out_1486 = erased
-- Once.CCC.Codegen.PushCheck._.fall
d_fall_1494 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fall_1494 = erased
-- Once.CCC.Codegen.PushCheck._.rest
d_rest_1506 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rest_1506 = erased
-- Once.CCC.Codegen.PushCheck._.entry
d_entry_1518 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_entry_1518 = erased
-- Once.CCC.Codegen.PushCheck._.rest2
d_rest2_1530 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rest2_1530 = erased
-- Once.CCC.Codegen.PushCheck._.outc
d_outc_1542 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_outc_1542 = erased
-- Once.CCC.Codegen.PushCheck._.pro
d_pro_1554 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pro_1554 = erased
-- Once.CCC.Codegen.PushCheck._.in′
d_in'8242'_1566 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_in'8242'_1566 = erased
-- Once.CCC.Codegen.PushCheck._.fl-pre
d_fl'45'pre_1578 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'pre_1578 = erased
-- Once.CCC.Codegen.PushCheck._.out-i
d_out'45'i_1594 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_out'45'i_1594 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_out'45'i_1594
du_out'45'i_1594 :: MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_out'45'i_1594
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe (\ v0 v1 -> coe du_t'8802'f_140)) erased
-- Once.CCC.Codegen.PushCheck._._.both
d_both_1608 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_both_1608 = erased
-- Once.CCC.Codegen.PushCheck.showN
d_showN_1678 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showN_1678 ~v0 = du_showN_1678
du_showN_1678 ::
  Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showN_1678 = coe MAlonzo.Code.Data.Nat.Show.d_show_56
-- Once.CCC.Codegen.PushCheck.showZ
d_showZ_1680 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showZ_1680 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20
        -> coe ("out" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22
        -> coe ("pro" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'in_24
        -> coe ("in" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.tagC
d_tagC_1682 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_3668 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_tagC_1682 ~v0 v1 = du_tagC_1682 v1
du_tagC_1682 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_3668 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_tagC_1682 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3670 v1
        -> coe ("label" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3672 v1
        -> coe ("jmp" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3674 v1
        -> coe ("btz" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3676 v1 v2 v3
        -> coe ("breg" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("entry/" :: Data.Text.Text) (coe du_showN_1678 v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3680 v1
        -> coe ("ret" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3682 v1
        -> coe ("call" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3684 v1 v2
        -> coe ("start" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3686
        -> coe ("leave" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3688 v1
        -> coe ("push" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3690 v1
        -> coe ("pop" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3692 v1 v2
        -> coe ("push-at" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3694 v1
        -> coe ("keep" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3696 v1
        -> coe ("call-top" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.tagL
d_tagL_1694 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_912 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_tagL_1694 ~v0 v1 = du_tagL_1694 v1
du_tagL_1694 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_912 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_tagL_1694 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_914 v1 v2
        -> coe ("l-take" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'give_916 v1 v2
        -> coe ("l-give" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_918 v1 v2
        -> coe ("l-bump" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v1 v2
        -> coe ("l-bumpt" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_922
        -> coe ("l-fits" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v1
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("l-room/" :: Data.Text.Text) (coe du_showN_1678 v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'link_926 v1 v2
        -> coe ("l-link" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'next_928 v1 v2
        -> coe ("l-next" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.tagI
d_tagI_1698 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_tagI_1698 ~v0 v1 = du_tagI_1698 v1
du_tagI_1698 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_tagI_1698 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3762 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("load/" :: Data.Text.Text) (coe du_tagS_1706 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3764 v1 v2
        -> coe ("store" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3766
        -> coe ("call-closure" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3772 v1 v2 v3
        -> coe ("sigop" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3774
        -> coe ("save-closure-reg" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3776 v1 v2
        -> coe ("alloc-heap" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3778 v1
        -> coe ("reg-op" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v1
        -> coe du_tagC_1682 (coe v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3782 v1
        -> coe ("free-heap" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3784 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_room_3730 v2 v3
               -> coe
                    MAlonzo.Code.Data.String.Base.d__'43''43'__20
                    ("room/" :: Data.Text.Text)
                    (coe
                       MAlonzo.Code.Data.String.Base.d__'43''43'__20
                       (coe du_showN_1678 v2)
                       (coe
                          MAlonzo.Code.Data.String.Base.d__'43''43'__20
                          ("," :: Data.Text.Text) (coe du_showN_1678 v3)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3786 v1 v2 v3
        -> coe ("free-chain" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v1
        -> coe du_tagL_1694 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck._.tagS
d_tagS_1706 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3740 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3740 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_tagS_1706 ~v0 ~v1 ~v2 v3 = du_tagS_1706 v3
du_tagS_1706 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3740 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_tagS_1706 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3742 v1
        -> coe ("reg" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3744 v1
        -> coe ("word" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3746 v1
        -> coe ("addr-slot" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_3748 v1 v2
        -> coe ("addr-at" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_3750 v1
        -> coe ("tag" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'const_3756 v1 v2 v3
        -> coe ("const" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_3758 v1
        -> coe ("code" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.yn1
d_yn1_1716 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_yn1_1716 ~v0 v1 v2 = du_yn1_1716 v1 v2
du_yn1_1716 ::
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_yn1_1716 v0 v1
  = if coe v0
      then coe ("" :: Data.Text.Text)
      else coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (" " :: Data.Text.Text) v1
-- Once.CCC.Codegen.PushCheck.around
d_around_1720 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_around_1720 v0 v1 v2 v3
  = case coe v3 of
      0 -> coe ("" :: Data.Text.Text)
      _ -> let v4 = subInt (coe v3) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe
                   du_at_1736 (coe v0) (coe v1) (coe v2)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.Flat.du_fetch_306 (coe v1) (coe v2)))
                (d_around_1720
                   (coe v0) (coe v1) (coe addInt (coe (1 :: Integer)) (coe v2))
                   (coe v4)))
-- Once.CCC.Codegen.PushCheck._.at
d_at_1736 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_at_1736 v0 v1 v2 ~v3 v4 = du_at_1736 v0 v1 v2 v4
du_at_1736 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_at_1736 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (" [" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_showN_1678 v2)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (" " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (coe du_tagI_1698 (coe v4))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (" " :: Data.Text.Text)
                         (coe
                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                            (d_showZ_1680 (coe d_Z_494 v0 v1 v2))
                            (coe
                               MAlonzo.Code.Data.String.Base.d__'43''43'__20
                               (" c" :: Data.Text.Text)
                               (coe
                                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                  (coe du_showN_1678 (coe d_C_496 v0 v1 v2))
                                  ("]" :: Data.Text.Text))))))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe ("" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.pushWhy
d_pushWhy_1740 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_pushWhy_1740 v0 v1
  = coe d_go_1814 (coe v0) (coe v1) (coe (0 :: Integer)) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.C
d_C_1750 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> Integer
d_C_1750 v0 v1 = coe d_C_496 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.O
d_O_1752 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> Bool
d_O_1752 v0 v1 = coe d_O_498 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.Z
d_Z_1754 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
d_Z_1754 v0 v1 = coe d_Z_494 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.allFrom
d_allFrom_1756 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_allFrom_1756 ~v0 ~v1 = du_allFrom_1756
du_allFrom_1756 ::
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_allFrom_1756 = coe du_allFrom_1298
-- Once.CCC.Codegen.PushCheck._._.allFrom-at
d_allFrom'45'at_1758 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_allFrom'45'at_1758 = erased
-- Once.CCC.Codegen.PushCheck._._.cl
d_cl_1760 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer -> Integer -> Bool
d_cl_1760 v0 v1 = coe d_cl_520 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.cl-ok
d_cl'45'ok_1762 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_cl'45'ok_1762 v0 v1 v2 v3 v4 v5 v6
  = coe du_cl'45'ok_532 (coe v0) (coe v1) v3
-- Once.CCC.Codegen.PushCheck._._.entryC
d_entryC_1764 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_entryC_1764 v0 v1 = coe d_entryC_558 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.fallC
d_fallC_1766 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_fallC_1766 v0 v1 = coe d_fallC_540 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.inC
d_inC_1768 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_inC_1768 v0 v1 = coe d_inC_644 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.inI
d_inI_1770 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_inI_1770 v0 v1 = coe d_inI_594 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.inS
d_inS_1772 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_inS_1772 v0 v1 v2 v3 v4 = coe du_inS_932 (coe v0) (coe v1) v2 v3
-- Once.CCC.Codegen.PushCheck._._.jt
d_jt_1774 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_jt_1774 v0 v1 = coe d_jt_500 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.jt-ok
d_jt'45'ok_1776 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jt'45'ok_1776 = erased
-- Once.CCC.Codegen.PushCheck._._.jumpC
d_jumpC_1778 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
d_jumpC_1778 v0 v1 = coe d_jumpC_546 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.jumpS
d_jumpS_1780 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jumpS_1780 = erased
-- Once.CCC.Codegen.PushCheck._._.keepsC
d_keepsC_1782 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> Bool
d_keepsC_1782 v0 v1 = coe d_keepsC_590 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.okAt
d_okAt_1784 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_okAt_1784 v0 v1 = coe d_okAt_714 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.okAt0
d_okAt0_1786 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_okAt0_1786 v0 v1 = coe d_okAt0_708 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.ot
d_ot_1788 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer -> Bool -> Bool
d_ot_1788 v0 v1 = coe d_ot_650 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.ot-ok
d_ot'45'ok_1790 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer ->
  Integer ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ot'45'ok_1790 = erased
-- Once.CCC.Codegen.PushCheck._._.outC
d_outC_1792 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_outC_1792 v0 v1 = coe d_outC_564 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.owedC
d_owedC_1794 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedC_1794 v0 v1 = coe d_owedC_702 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.owedI
d_owedI_1796 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedI_1796 v0 v1 = coe d_owedI_696 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.owedJ
d_owedJ_1798 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
d_owedJ_1798 v0 v1 = coe d_owedJ_684 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.owedJS
d_owedJS_1800 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_owedJS_1800 = erased
-- Once.CCC.Codegen.PushCheck._._.owedS
d_owedS_1802 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_owedS_1802 ~v0 ~v1 = du_owedS_1802
du_owedS_1802 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_owedS_1802 v0 v1 v2 = coe du_owedS_1272 v1
-- Once.CCC.Codegen.PushCheck._._.owedX
d_owedX_1804 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedX_1804 v0 v1 = coe d_owedX_672 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.owedXS
d_owedXS_1806 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_owedXS_1806 ~v0 ~v1 = du_owedXS_1806
du_owedXS_1806 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
du_owedXS_1806 v0 v1 v2 = coe du_owedXS_1188 v1 v2
-- Once.CCC.Codegen.PushCheck._._.proC
d_proC_1808 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_proC_1808 v0 v1 = coe d_proC_584 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.proI
d_proI_1810 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_proI_1810 v0 v1 = coe d_proI_570 (coe v0) (coe v1)
-- Once.CCC.Codegen.PushCheck._._.proS
d_proS_1812 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_74
d_proS_1812 v0 v1 v2 v3 v4
  = coe du_proS_808 (coe v0) (coe v1) v2 v3
-- Once.CCC.Codegen.PushCheck._.go
d_go_1814 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_go_1814 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe ("ok" :: Data.Text.Text)
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_okAt_714 (coe v0) (coe v1) (coe v2) (coe v4))
             (coe
                d_go_1814 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                ("pc " :: Data.Text.Text)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (coe du_showN_1678 v2)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (" fails:" :: Data.Text.Text)
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (coe
                            du_yn1_1716 (coe d_fallC_540 (coe v0) (coe v1) (coe v2) (coe v4))
                            (coe ("fall" :: Data.Text.Text)))
                         (coe
                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                            (coe
                               du_yn1_1716
                               (coe
                                  d_jumpC_546 (coe v0) (coe v1) (coe v2)
                                  (coe
                                     MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_194 (coe v4)))
                               (coe ("jump" :: Data.Text.Text)))
                            (coe
                               MAlonzo.Code.Data.String.Base.d__'43''43'__20
                               (coe
                                  du_yn1_1716 (coe d_entryC_558 (coe v0) (coe v1) (coe v2) (coe v4))
                                  (coe ("entry" :: Data.Text.Text)))
                               (coe
                                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                  (coe
                                     du_yn1_1716
                                     (coe d_outC_564 (coe v0) (coe v1) (coe v2) (coe v4))
                                     (coe ("out" :: Data.Text.Text)))
                                  (coe
                                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                     (coe
                                        du_yn1_1716
                                        (coe d_proC_584 (coe v0) (coe v1) (coe v2) (coe v4))
                                        (coe ("pro" :: Data.Text.Text)))
                                     (coe
                                        MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                        (coe
                                           du_yn1_1716
                                           (coe d_inC_644 (coe v0) (coe v1) (coe v2) (coe v4))
                                           (coe ("in" :: Data.Text.Text)))
                                        (coe
                                           MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                           (" around:" :: Data.Text.Text)
                                           (d_around_1720
                                              (coe v0) (coe v1)
                                              (coe
                                                 MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v2
                                                 (4 :: Integer))
                                              (coe (8 :: Integer)))))))))))))
      _ -> MAlonzo.RTE.mazUnreachableError
