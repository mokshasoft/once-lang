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
import qualified MAlonzo.Code.Once.Spec.Name

-- Once.CCC.Codegen.PushCheck._.BumpI
d_BumpI_12 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> Integer) ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> ()
d_BumpI_12 = erased
-- Once.CCC.Codegen.PushCheck._.InI
d_InI_14 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18) ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> ()
d_InI_14 = erased
-- Once.CCC.Codegen.PushCheck._.OutI
d_OutI_16 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18) ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> ()
d_OutI_16 = erased
-- Once.CCC.Codegen.PushCheck._.OwedI
d_OwedI_18 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18) ->
  (Integer -> Integer) ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> ()
d_OwedI_18 = erased
-- Once.CCC.Codegen.PushCheck._.OwedX
d_OwedX_20 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18) ->
  (Integer -> Integer) ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> ()
d_OwedX_20 = erased
-- Once.CCC.Codegen.PushCheck._.ProI
d_ProI_22 a0 a1 a2 a3 a4 a5 = ()
-- Once.CCC.Codegen.PushCheck._.PushCert
d_PushCert_24 a0 a1 = ()
-- Once.CCC.Codegen.PushCheck._.Zone
d_Zone_28 a0 = ()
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
-- Once.CCC.Codegen.PushCheck._.PushCert.b-rules
d_b'45'rules_66 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_296 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_b'45'rules_66 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.d_b'45'rules_342
      (coe v0)
-- Once.CCC.Codegen.PushCheck._.PushCert.bmp
d_bmp_68 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_296 ->
  Integer -> Bool
d_bmp_68 v0
  = coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.d_bmp_336 (coe v0)
-- Once.CCC.Codegen.PushCheck._.PushCert.cred
d_cred_70 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_296 ->
  Integer -> Integer
d_cred_70 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.d_cred_324 (coe v0)
-- Once.CCC.Codegen.PushCheck._.PushCert.o-rules
d_o'45'rules_72 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_296 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_o'45'rules_72 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.d_o'45'rules_334
      (coe v0)
-- Once.CCC.Codegen.PushCheck._.PushCert.owed
d_owed_74 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_296 ->
  Integer -> Bool
d_owed_74 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.d_owed_328 (coe v0)
-- Once.CCC.Codegen.PushCheck._.PushCert.rules
d_rules_76 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_296 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ZoneRules_140
d_rules_76 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.d_rules_326 (coe v0)
-- Once.CCC.Codegen.PushCheck._.PushCert.zone
d_zone_78 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_296 ->
  Integer -> MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
d_zone_78 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.d_zone_322 (coe v0)
-- Once.CCC.Codegen.PushCheck._.fetch
d_fetch_104 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760
d_fetch_104 ~v0 = du_fetch_104
du_fetch_104 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760
du_fetch_104 = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_fetch_306
-- Once.CCC.Codegen.PushCheck._.find-label
d_find'45'label_108 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Maybe Integer
d_find'45'label_108 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
-- Once.CCC.Codegen.PushCheck.∧₁
d_'8743''8321'_114 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''8321'_114 = erased
-- Once.CCC.Codegen.PushCheck.∧₂
d_'8743''8322'_120 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''8322'_120 = erased
-- Once.CCC.Codegen.PushCheck.imp
d_imp_124 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> Bool -> Bool
d_imp_124 ~v0 v1 v2 = du_imp_124 v1 v2
du_imp_124 :: Bool -> Bool -> Bool
du_imp_124 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0) (coe v1)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
-- Once.CCC.Codegen.PushCheck.imp-e
d_imp'45'e_134 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_imp'45'e_134 = erased
-- Once.CCC.Codegen.PushCheck.not-e
d_not'45'e_140 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_not'45'e_140 = erased
-- Once.CCC.Codegen.PushCheck.t≢f
d_t'8802'f_144 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> () -> AgdaAny
d_t'8802'f_144 ~v0 ~v1 ~v2 = du_t'8802'f_144
du_t'8802'f_144 :: AgdaAny
du_t'8802'f_144 = MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.leb
d_leb_150 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_leb_150 ~v0 v1 ~v2 ~v3 = du_leb_150 v1
du_leb_150 :: Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_leb_150 v0
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''7495''8658''8804'_2854
      (coe v0)
-- Once.CCC.Codegen.PushCheck._==Z_
d__'61''61'Z__158 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d__'61''61'Z__158 ~v0 v1 v2 = du__'61''61'Z__158 v1 v2
du__'61''61'Z__158 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du__'61''61'Z__158 v0 v1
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
d_'61''61'Z'45'ok_164 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'61''61'Z'45'ok_164 = erased
-- Once.CCC.Codegen.PushCheck.isOut
d_isOut_166 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_isOut_166 ~v0 v1 = du_isOut_166 v1
du_isOut_166 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_isOut_166 v0
  = coe
      du__'61''61'Z__158 (coe v0)
      (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20)
-- Once.CCC.Codegen.PushCheck.isPro
d_isPro_168 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_isPro_168 ~v0 v1 = du_isPro_168 v1
du_isPro_168 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_isPro_168 v0
  = coe
      du__'61''61'Z__158 (coe v0)
      (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22)
-- Once.CCC.Codegen.PushCheck.isIn
d_isIn_170 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_isIn_170 ~v0 v1 = du_isIn_170 v1
du_isIn_170 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_isIn_170 v0
  = coe
      du__'61''61'Z__158 (coe v0)
      (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'in_24)
-- Once.CCC.Codegen.PushCheck.notPro
d_notPro_172 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_notPro_172 ~v0 v1 = du_notPro_172 v1
du_notPro_172 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_notPro_172 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_isPro_168 (coe v0))
-- Once.CCC.Codegen.PushCheck.notIn
d_notIn_174 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_notIn_174 ~v0 v1 = du_notIn_174 v1
du_notIn_174 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_notIn_174 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_isIn_170 (coe v0))
-- Once.CCC.Codegen.PushCheck.notIn-ok
d_notIn'45'ok_188 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_notIn'45'ok_188 ~v0 v1 ~v2 = du_notIn'45'ok_188 v1
du_notIn'45'ok_188 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_notIn'45'ok_188 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.notPro-of
d_notPro'45'of_192 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_notPro'45'of_192 = erased
-- Once.CCC.Codegen.PushCheck.isLroom
d_isLroom_194 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_isLroom_194 ~v0 v1 = du_isLroom_194 v1
du_isLroom_194 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_isLroom_194 v0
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
d_isR0_196 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> Integer -> Bool
d_isR0_196 ~v0 v1 v2 = du_isR0_196 v1 v2
du_isR0_196 :: Integer -> Integer -> Bool
du_isR0_196 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         0 -> case coe v1 of
                0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v2
         _ -> coe v2)
-- Once.CCC.Codegen.PushCheck.proAhead
d_proAhead_198 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_proAhead_198 ~v0 v1 = du_proAhead_198 v1
du_proAhead_198 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_proAhead_198 v0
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
                                     0 -> coe du_proAhead_198 (coe v3)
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
d_pushesOn_202 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_pushesOn_202 ~v0 v1 = du_pushesOn_202 v1
du_pushesOn_202 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_pushesOn_202 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v1 v2
        -> let v3 = coe du_pushesOn_202 (coe v2) in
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
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3694 v5
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3696 v5
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       _ -> coe v3
                _ -> coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.walkAhead
d_walkAhead_206 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_walkAhead_206 ~v0 v1 = du_walkAhead_206 v1
du_walkAhead_206 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_walkAhead_206 v0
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
                                     0 -> coe du_pushesOn_202 (coe v3)
                                     _ -> coe v1
                              _ -> coe v1
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.PushCheck.opens
d_opens_210 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_opens_210 ~v0 v1 = du_opens_210 v1
du_opens_210 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_opens_210 v0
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
d_zoneHere_212 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
d_zoneHere_212 ~v0 v1 v2 v3 = du_zoneHere_212 v1 v2 v3
du_zoneHere_212 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
du_zoneHere_212 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v3
        -> case coe v3 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe
                       MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                       (coe du_proAhead_198 (coe v2)) (coe du_walkAhead_206 (coe v2)))
                    (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22)
                    (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20)
             _ -> coe v0
      _ -> coe v0
-- Once.CCC.Codegen.PushCheck.zoneNext
d_zoneNext_218 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
d_zoneNext_218 ~v0 v1 v2 v3 = du_zoneNext_218 v1 v2 v3
du_zoneNext_218 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
du_zoneNext_218 v0 v1 v2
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
                                         (coe du_opens_210 (coe v2))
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
d_zones_224 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18]
d_zones_224 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             du_zs_236 (coe v0) (coe du_zoneHere_212 (coe v1) (coe v3) (coe v4))
             (coe v3) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck._.zs
d_zs_236 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18]
d_zs_236 v0 ~v1 ~v2 ~v3 v4 v5 v6 = du_zs_236 v0 v4 v5 v6
du_zs_236 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18]
du_zs_236 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
      (coe
         d_zones_224 (coe v0)
         (coe du_zoneNext_218 (coe v1) (coe v2) (coe v3)) (coe v3))
-- Once.CCC.Codegen.PushCheck.Lbls
d_Lbls_244 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 -> ()
d_Lbls_244 = erased
-- Once.CCC.Codegen.PushCheck.look
d_look_246 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer
d_look_246 ~v0 v1 v2 = du_look_246 v1 v2
du_look_246 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Integer
du_look_246 v0 v1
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
                    (coe v5) (coe du_look_246 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.entryFrame
d_entryFrame_256 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  Integer
d_entryFrame_256 ~v0 v1 = du_entryFrame_256 v1
du_entryFrame_256 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  Integer
du_entryFrame_256 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v3
                  -> case coe v3 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v4 v5
                         -> coe v5
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.PushCheck.frameAt
d_frameAt_260 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer
d_frameAt_260 v0 v1 v2
  = coe
      du_at_270 (coe v1)
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'fn_300 (coe v0)
         (coe v1) (coe v2))
-- Once.CCC.Codegen.PushCheck._.at
d_at_270 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe Integer -> Integer
d_at_270 ~v0 v1 ~v2 v3 = du_at_270 v1 v3
du_at_270 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer -> Integer
du_at_270 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             du_entryFrame_256
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.du_fetch_306 (coe v0) (coe v2))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe (0 :: Integer)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.credStep
d_credStep_274 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  Integer
d_credStep_274 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3772 v5 v6 v7
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
             (coe
                MAlonzo.Code.Once.CCC.Codegen.StackDepth.du_sigop'45'need_70
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'rooms_182 (coe v0))
                (coe v7))
             (coe v3)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v5
        -> case coe v5 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3672 v6
               -> coe du_look_246 (coe v2) (coe v6)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3674 v6
               -> coe
                    MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                    (coe du_look_246 (coe v2) (coe v6)) (coe v3)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3676 v6 v7 v8
               -> coe
                    MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                    (coe du_look_246 (coe v2) (coe v8)) (coe v3)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v6 v7
               -> coe v7
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3680 v6
               -> coe (0 :: Integer)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3688 v6
               -> coe (0 :: Integer)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3690 v6
               -> coe MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v3 (1 :: Integer)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3692 v6 v7
               -> coe (0 :: Integer)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3694 v6
               -> coe addInt (coe (1 :: Integer)) (coe v3)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3696 v6
               -> coe
                    MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                    (coe addInt (coe (1 :: Integer)) (coe v1 v6)) (coe v3)
             _ -> coe v3
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v5
        -> case coe v5 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v6
               -> coe (0 :: Integer)
             _ -> coe v3
      _ -> coe v3
-- Once.CCC.Codegen.PushCheck.addL
d_addL_366 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_addL_366 ~v0 v1 v2 v3 = du_addL_366 v1 v2 v3
du_addL_366 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_addL_366 v0 v1 v2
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
d_Back_376 a0 = ()
data T_Back_376
  = C_back_390 [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] Integer
               [Integer]
-- Once.CCC.Codegen.PushCheck.Back.lbls
d_lbls_384 ::
  T_Back_376 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_lbls_384 v0
  = case coe v0 of
      C_back_390 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.Back.top
d_top_386 :: T_Back_376 -> Integer
d_top_386 v0
  = case coe v0 of
      C_back_390 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.Back.tbl
d_tbl_388 :: T_Back_376 -> [Integer]
d_tbl_388 v0
  = case coe v0 of
      C_back_390 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.backStep
d_backStep_392 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  T_Back_376 -> T_Back_376
d_backStep_392 v0 v1 v2 v3
  = case coe v3 of
      C_back_390 v4 v5 v6
        -> coe
             du_at_408 (coe v2) (coe v4) (coe v6)
             (coe d_credStep_274 (coe v0) (coe v1) (coe v4) (coe v5) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck._.at
d_at_408 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> [Integer] -> Integer -> T_Back_376
d_at_408 ~v0 ~v1 v2 v3 ~v4 v5 v6 = du_at_408 v2 v3 v5 v6
du_at_408 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [Integer] -> Integer -> T_Back_376
du_at_408 v0 v1 v2 v3
  = coe
      C_back_390 (coe du_addL_366 (coe v1) (coe v3) (coe v0)) (coe v3)
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3) (coe v2))
-- Once.CCC.Codegen.PushCheck.creds
d_creds_412 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Back_376
d_creds_412 v0 v1 v2
  = case coe v2 of
      [] -> coe C_back_390 (coe v2) (coe (0 :: Integer)) (coe v2)
      (:) v3 v4
        -> coe
             d_backStep_392 (coe v0) (coe v1) (coe v3)
             (coe d_creds_412 (coe v0) (coe v1) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.isBumpt
d_isBumpt_422 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_isBumpt_422 ~v0 v1 = du_isBumpt_422 v1
du_isBumpt_422 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_isBumpt_422 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v3 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.PushCheck.calleeOf
d_calleeOf_424 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  Maybe MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_calleeOf_424 ~v0 v1 = du_calleeOf_424 v1
du_calleeOf_424 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  Maybe MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
du_calleeOf_424 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3696 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3)
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.PushCheck.bumpsOn
d_bumpsOn_428 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_bumpsOn_428 ~v0 v1 = du_bumpsOn_428 v1
du_bumpsOn_428 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_bumpsOn_428 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v1 v2
        -> let v3
                 = MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                     (coe du_isBumpt_422 (coe v1)) (coe du_bumpsOn_428 (coe v2)) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v4
                  -> case coe v4 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v5 v6
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                       _ -> coe v3
                _ -> coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.bumpHere
d_bumpHere_434 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_bumpHere_434 ~v0 v1 v2 v3 = du_bumpHere_434 v1 v2 v3
du_bumpHere_434 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_bumpHere_434 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v3
        -> case coe v3 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v4 v5
               -> coe du_bumpsOn_428 (coe v2)
             _ -> coe v0
      _ -> coe v0
-- Once.CCC.Codegen.PushCheck.bumps
d_bumps_440 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [Bool]
d_bumps_440 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             du_at_452 (coe v0) (coe v4)
             (coe du_bumpHere_434 (coe v1) (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck._.at
d_at_452 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Bool -> [Bool]
d_at_452 v0 ~v1 ~v2 v3 v4 = du_at_452 v0 v3 v4
du_at_452 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Bool -> [Bool]
du_at_452 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
      (coe d_bumps_440 (coe v0) (coe v2) (coe v1))
-- Once.CCC.Codegen.PushCheck.LblsB
d_LblsB_456 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 -> ()
d_LblsB_456 = erased
-- Once.CCC.Codegen.PushCheck.lookB
d_lookB_458 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Bool
d_lookB_458 ~v0 v1 v2 = du_lookB_458 v1 v2
du_lookB_458 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Bool
du_lookB_458 v0 v1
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
                    (coe du_lookB_458 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.owedNext
d_owedNext_468 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedNext_468 ~v0 v1 v2 = du_owedNext_468 v1 v2
du_owedNext_468 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_owedNext_468 v0 v1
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
d_owedHere_472 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedHere_472 ~v0 v1 v2 v3 = du_owedHere_472 v1 v2 v3
du_owedHere_472 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_owedHere_472 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v3
        -> case coe v3 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3670 v4
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8744'__30 (coe v1)
                    (coe du_lookB_458 (coe v0) (coe v4))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v4 v5
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> coe v1
      _ -> coe v1
-- Once.CCC.Codegen.PushCheck.owedJump
d_owedJump_486 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_owedJump_486 ~v0 v1 v2 v3 = du_owedJump_486 v1 v2 v3
du_owedJump_486 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_owedJump_486 v0 v1 v2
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
d_Fwd_510 a0 = ()
data T_Fwd_510
  = C_fwd_520 [Bool] [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
-- Once.CCC.Codegen.PushCheck.Fwd.tblO
d_tblO_516 :: T_Fwd_510 -> [Bool]
d_tblO_516 v0
  = case coe v0 of
      C_fwd_520 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.Fwd.jmps
d_jmps_518 :: T_Fwd_510 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_jmps_518 v0
  = case coe v0 of
      C_fwd_520 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.owedPass
d_owedPass_522 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Fwd_510
d_owedPass_522 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe C_fwd_520 (coe v3) (coe v3)
      (:) v4 v5
        -> coe
             du_at_540 (coe v0) (coe v1) (coe v4) (coe v5)
             (coe du_owedHere_472 (coe v1) (coe v2) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck._.at
d_at_540 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Bool -> T_Fwd_510
d_at_540 v0 v1 ~v2 v3 v4 v5 = du_at_540 v0 v1 v3 v4 v5
du_at_540 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Bool -> T_Fwd_510
du_at_540 v0 v1 v2 v3 v4
  = coe
      C_fwd_520
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
         (coe
            d_tblO_516
            (coe
               d_owedPass_522 (coe v0) (coe v1)
               (coe du_owedNext_468 (coe v4) (coe v2)) (coe v3))))
      (coe
         du_owedJump_486 (coe v4) (coe v2)
         (coe
            d_jmps_518
            (coe
               d_owedPass_522 (coe v0) (coe v1)
               (coe du_owedNext_468 (coe v4) (coe v2)) (coe v3))))
-- Once.CCC.Codegen.PushCheck.owedIter
d_owedIter_546 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [Bool]
d_owedIter_546 v0 v1 v2 v3
  = case coe v1 of
      0 -> coe
             d_tblO_516
             (coe
                d_owedPass_522 (coe v0) (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v3))
      _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                d_owedIter_546 (coe v0) (coe v4)
                (coe
                   d_jmps_518
                   (coe
                      d_owedPass_522 (coe v0) (coe v2)
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v3)))
                (coe v3))
-- Once.CCC.Codegen.PushCheck.nLabels
d_nLabels_558 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer
d_nLabels_558 ~v0 v1 = du_nLabels_558 v1
du_nLabels_558 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer
du_nLabels_558 v0
  = case coe v0 of
      [] -> coe (0 :: Integer)
      (:) v1 v2
        -> let v3 = coe du_nLabels_558 (coe v2) in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v4
                  -> case coe v4 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3670 v5
                         -> coe addInt (coe (1 :: Integer)) (coe du_nLabels_558 (coe v2))
                       _ -> coe v3
                _ -> coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.lookupD
d_lookupD_566 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () -> AgdaAny -> [AgdaAny] -> Integer -> AgdaAny
d_lookupD_566 ~v0 ~v1 v2 v3 v4 = du_lookupD_566 v2 v3 v4
du_lookupD_566 :: AgdaAny -> [AgdaAny] -> Integer -> AgdaAny
du_lookupD_566 v0 v1 v2
  = case coe v1 of
      [] -> coe v0
      (:) v3 v4
        -> case coe v2 of
             0 -> coe v3
             _ -> let v5 = subInt (coe v2) (coe (1 :: Integer)) in
                  coe (coe du_lookupD_566 (coe v0) (coe v4) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.Tables
d_Tables_580 a0 = ()
data T_Tables_580
  = C_tables_598 [MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18]
                 [Integer] [Bool] [Bool]
-- Once.CCC.Codegen.PushCheck.Tables.zoneT
d_zoneT_590 ::
  T_Tables_580 ->
  [MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18]
d_zoneT_590 v0
  = case coe v0 of
      C_tables_598 v1 v2 v3 v4 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.Tables.credT
d_credT_592 :: T_Tables_580 -> [Integer]
d_credT_592 v0
  = case coe v0 of
      C_tables_598 v1 v2 v3 v4 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.Tables.bumpT
d_bumpT_594 :: T_Tables_580 -> [Bool]
d_bumpT_594 v0
  = case coe v0 of
      C_tables_598 v1 v2 v3 v4 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.Tables.owedT
d_owedT_596 :: T_Tables_580 -> [Bool]
d_owedT_596 v0
  = case coe v0 of
      C_tables_598 v1 v2 v3 v4 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.tablesOf
d_tablesOf_600 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580
d_tablesOf_600 v0 v1
  = coe
      C_tables_598
      (coe
         d_zones_224 (coe v0)
         (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20)
         (coe v1))
      (coe
         d_tbl_388
         (coe
            d_creds_412 (coe v0) (coe d_frameAt_260 (coe v0) (coe v1))
            (coe v1)))
      (coe
         d_bumps_440 (coe v0) (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
         (coe v1))
      (coe
         d_owedIter_546 (coe v0) (coe du_nLabels_558 (coe v1))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v1))
-- Once.CCC.Codegen.PushCheck.At.Z
d_Z_610 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer -> MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
d_Z_610 ~v0 ~v1 v2 = du_Z_610 v2
du_Z_610 ::
  T_Tables_580 ->
  Integer -> MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
du_Z_610 v0
  = coe
      du_lookupD_566
      (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20)
      (coe d_zoneT_590 (coe v0))
-- Once.CCC.Codegen.PushCheck.At.C
d_C_612 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 -> Integer -> Integer
d_C_612 ~v0 ~v1 v2 = du_C_612 v2
du_C_612 :: T_Tables_580 -> Integer -> Integer
du_C_612 v0
  = coe
      du_lookupD_566 (coe (0 :: Integer)) (coe d_credT_592 (coe v0))
-- Once.CCC.Codegen.PushCheck.At.B
d_B_614 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 -> Integer -> Bool
d_B_614 ~v0 ~v1 v2 = du_B_614 v2
du_B_614 :: T_Tables_580 -> Integer -> Bool
du_B_614 v0
  = coe
      du_lookupD_566 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      (coe d_bumpT_594 (coe v0))
-- Once.CCC.Codegen.PushCheck.At.O
d_O_616 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 -> Integer -> Bool
d_O_616 ~v0 ~v1 v2 = du_O_616 v2
du_O_616 :: T_Tables_580 -> Integer -> Bool
du_O_616 v0
  = coe
      du_lookupD_566 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      (coe d_owedT_596 (coe v0))
-- Once.CCC.Codegen.PushCheck.At.jt
d_jt_618 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_jt_618 ~v0 ~v1 v2 v3 v4 = du_jt_618 v2 v3 v4
du_jt_618 ::
  T_Tables_580 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_jt_618 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe du__'61''61'Z__158 (coe du_Z_610 v0 v3) (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.jt-ok
d_jt'45'ok_630 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Maybe Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jt'45'ok_630 = erased
-- Once.CCC.Codegen.PushCheck.At.cl
d_cl_638 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 -> Maybe Integer -> Integer -> Bool
d_cl_638 ~v0 ~v1 v2 v3 v4 = du_cl_638 v2 v3 v4
du_cl_638 :: T_Tables_580 -> Maybe Integer -> Integer -> Bool
du_cl_638 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe du_C_612 v0 v3)
             (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.cl-ok
d_cl'45'ok_650 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_cl'45'ok_650 ~v0 ~v1 v2 ~v3 v4 ~v5 ~v6 ~v7
  = du_cl'45'ok_650 v2 v4
du_cl'45'ok_650 ::
  T_Tables_580 -> Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_cl'45'ok_650 v0 v1 = coe du_leb_150 (coe du_C_612 v0 v1)
-- Once.CCC.Codegen.PushCheck.At.fallC
d_fallC_658 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_fallC_658 ~v0 ~v1 v2 v3 v4 = du_fallC_658 v2 v3 v4
du_fallC_658 ::
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_fallC_658 v0 v1 v2
  = coe
      du_imp_124
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_falls'45'k_256
            (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_194 (coe v2)))
         (coe du_notPro_172 (coe du_Z_610 v0 v1)))
      (coe
         du__'61''61'Z__158
         (coe du_Z_610 v0 (addInt (coe (1 :: Integer)) (coe v1)))
         (coe du_Z_610 v0 v1))
-- Once.CCC.Codegen.PushCheck.At.jumpC
d_jumpC_664 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
d_jumpC_664 v0 v1 v2 v3 v4
  = let v5 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'jump_154 v6
           -> coe
                du_jt_618 (coe v2)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                   (coe v1) (coe v6))
                (coe du_Z_610 v2 v3)
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'branch_156 v6
           -> coe
                du_jt_618 (coe v2)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                   (coe v1) (coe v6))
                (coe du_Z_610 v2 v3)
         _ -> coe v5)
-- Once.CCC.Codegen.PushCheck.At.entryC
d_entryC_676 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_entryC_676 ~v0 ~v1 v2 v3 v4 = du_entryC_676 v2 v3 v4
du_entryC_676 ::
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_entryC_676 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v4
           -> case coe v4 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v5 v6
                  -> coe du_notIn_174 (coe du_Z_610 v0 v1)
                _ -> coe v3
         _ -> coe v3)
-- Once.CCC.Codegen.PushCheck.At.outC
d_outC_682 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_outC_682 ~v0 ~v1 v2 v3 v4 = du_outC_682 v2 v3 v4
du_outC_682 ::
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_outC_682 v0 v1 v2
  = coe
      du_imp_124 (coe du_isOut_166 (coe du_Z_610 v0 v1))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_isLroom_194 (coe v2)))
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe
               MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.du_pushOnly_32
               (coe v2))))
-- Once.CCC.Codegen.PushCheck.At.proI
d_proI_688 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_proI_688 ~v0 ~v1 v2 v3 v4 = du_proI_688 v2 v3 v4
du_proI_688 ::
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_proI_688 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v2 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v4
           -> case coe v4 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v5 v6
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          du__'61''61'Z__158
                          (coe du_Z_610 v0 (addInt (coe (1 :: Integer)) (coe v1)))
                          (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                             (coe du_C_612 v0 (addInt (coe (1 :: Integer)) (coe v1)))
                             (coe (0 :: Integer)))
                          (coe
                             MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v6)
                             (coe du_C_612 v0 v1)))
                _ -> coe v3
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3784 v4
           -> case coe v4 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_room_3730 v5 v6
                  -> case coe v5 of
                       0 -> case coe v6 of
                              0 -> coe
                                     MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                                     (coe
                                        MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                        (coe
                                           du__'61''61'Z__158
                                           (coe du_Z_610 v0 (addInt (coe (1 :: Integer)) (coe v1)))
                                           (coe
                                              MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22))
                                        (coe
                                           MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                                           (coe du_C_612 v0 (addInt (coe (1 :: Integer)) (coe v1)))
                                           (coe (0 :: Integer))))
                                     (coe
                                        MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                        (coe
                                           du__'61''61'Z__158
                                           (coe du_Z_610 v0 (addInt (coe (1 :: Integer)) (coe v1)))
                                           (coe
                                              MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'in_24))
                                        (coe
                                           MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                                           (coe du_C_612 v0 (addInt (coe (1 :: Integer)) (coe v1)))
                                           (coe (0 :: Integer))))
                              _ -> coe v3
                       _ -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v4
           -> case coe v4 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v5
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          du__'61''61'Z__158
                          (coe du_Z_610 v0 (addInt (coe (1 :: Integer)) (coe v1)))
                          (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'in_24))
                       (coe
                          MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                          (coe du_C_612 v0 (addInt (coe (1 :: Integer)) (coe v1))) (coe v5))
                _ -> coe v3
         _ -> coe v3)
-- Once.CCC.Codegen.PushCheck.At.proC
d_proC_702 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_proC_702 ~v0 ~v1 v2 v3 v4 = du_proC_702 v2 v3 v4
du_proC_702 ::
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_proC_702 v0 v1 v2
  = coe
      du_imp_124 (coe du_isPro_168 (coe du_Z_610 v0 v1))
      (coe du_proI_688 (coe v0) (coe v1) (coe v2))
-- Once.CCC.Codegen.PushCheck.At.keepsC
d_keepsC_708 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 -> Integer -> Bool
d_keepsC_708 ~v0 ~v1 v2 v3 = du_keepsC_708 v2 v3
du_keepsC_708 :: T_Tables_580 -> Integer -> Bool
du_keepsC_708 v0 v1
  = coe
      MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
      (coe du_C_612 v0 (addInt (coe (1 :: Integer)) (coe v1)))
      (coe du_C_612 v0 v1)
-- Once.CCC.Codegen.PushCheck.At.inI
d_inI_712 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_inI_712 v0 v1 v2 v3 v4
  = let v5
          = MAlonzo.Code.Data.Bool.Base.d__'8743'__24
              (coe
                 MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.du_inPlain_28 (coe v4))
              (coe du_keepsC_708 (coe v2) (coe v3)) in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3772 v6 v7 v8
           -> coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                   (coe
                      MAlonzo.Code.Once.CCC.Codegen.StackDepth.du_sigop'45'need_70
                      (coe
                         MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'rooms_182 (coe v0))
                      (coe v8))
                   (coe du_C_612 v2 v3))
                (coe du_keepsC_708 (coe v2) (coe v3))
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v6
           -> case coe v6 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3672 v7
                  -> coe
                       du_cl_638 (coe v2)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                          (coe v1) (coe v7))
                       (coe du_C_612 v2 v3)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3674 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          du_cl_638 (coe v2)
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                             (coe v1) (coe v7))
                          (coe du_C_612 v2 v3))
                       (coe du_keepsC_708 (coe v2) (coe v3))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3676 v7 v8 v9
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          du_cl_638 (coe v2)
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                             (coe v1) (coe v9))
                          (coe du_C_612 v2 v3))
                       (coe du_keepsC_708 (coe v2) (coe v3))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3680 v7
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3688 v7
                  -> coe
                       MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                       (coe du_C_612 v2 (addInt (coe (1 :: Integer)) (coe v3)))
                       (coe (0 :: Integer))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3690 v7
                  -> coe
                       MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                       (coe du_C_612 v2 (addInt (coe (1 :: Integer)) (coe v3)))
                       (coe addInt (coe (1 :: Integer)) (coe du_C_612 v2 v3))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3692 v7 v8
                  -> coe
                       MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                       (coe du_C_612 v2 (addInt (coe (1 :: Integer)) (coe v3)))
                       (coe (0 :: Integer))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3694 v7
                  -> coe
                       MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                       (coe
                          addInt (coe (1 :: Integer))
                          (coe du_C_612 v2 (addInt (coe (1 :: Integer)) (coe v3))))
                       (coe du_C_612 v2 v3)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3696 v7
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe (1 :: Integer))
                          (coe du_C_612 v2 v3))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe du_keepsC_708 (coe v2) (coe v3))
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                             (coe
                                du_jt_618 (coe v2)
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'fn_300 (coe v0)
                                   (coe v1) (coe v7))
                                (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22))
                             (coe
                                du_cl_638 (coe v2)
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'fn_300 (coe v0)
                                   (coe v1) (coe v7))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 (coe du_C_612 v2 v3)
                                   (1 :: Integer)))))
                _ -> coe v5
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3784 v6
           -> case coe v6 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_room_3730 v7 v8
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe du_isR0_196 (coe v7) (coe v8))
                       (coe du_keepsC_708 (coe v2) (coe v3))
                _ -> MAlonzo.RTE.mazUnreachableError
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v6
           -> case coe v6 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v7 v8
                  -> coe
                       MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                       (coe du_C_612 v2 (addInt (coe (1 :: Integer)) (coe v3)))
                       (coe (0 :: Integer))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_922
                  -> coe du_keepsC_708 (coe v2) (coe v3)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v7
                  -> coe
                       MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                       (coe du_C_612 v2 (addInt (coe (1 :: Integer)) (coe v3))) (coe v7)
                _ -> coe v5
         _ -> coe v5)
-- Once.CCC.Codegen.PushCheck.At.inC
d_inC_762 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_inC_762 v0 v1 v2 v3 v4
  = coe
      du_imp_124 (coe du_isIn_170 (coe du_Z_610 v2 v3))
      (coe d_inI_712 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
-- Once.CCC.Codegen.PushCheck.At.ot
d_ot_768 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 -> Maybe Integer -> Bool -> Bool
d_ot_768 ~v0 ~v1 v2 v3 v4 = du_ot_768 v2 v3 v4
du_ot_768 :: T_Tables_580 -> Maybe Integer -> Bool -> Bool
du_ot_768 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe du_imp_124 (coe v2) (coe du_O_616 v0 v3)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.ot-ok
d_ot'45'ok_780 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Maybe Integer ->
  Integer ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ot'45'ok_780 = erased
-- Once.CCC.Codegen.PushCheck.At.owedX
d_owedX_790 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedX_790 v0 v1 v2 v3 v4
  = let v5 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v6
           -> case coe v6 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3680 v7
                  -> coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_O_616 v2 v3)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3696 v7
                  -> coe
                       du_ot_768 (coe v2)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'fn_300 (coe v0)
                          (coe v1) (coe v7))
                       (coe du_O_616 v2 v3)
                _ -> coe v5
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v6
           -> case coe v6 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v7 v8
                  -> coe du_O_616 v2 (addInt (coe (1 :: Integer)) (coe v3))
                _ -> coe v5
         _ -> coe v5)
-- Once.CCC.Codegen.PushCheck.At.owedJ
d_owedJ_802 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
d_owedJ_802 v0 v1 v2 v3 v4
  = let v5 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'jump_154 v6
           -> coe
                du_ot_768 (coe v2)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                   (coe v1) (coe v6))
                (coe du_O_616 v2 v3)
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'branch_156 v6
           -> coe
                du_ot_768 (coe v2)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                   (coe v1) (coe v6))
                (coe du_O_616 v2 v3)
         _ -> coe v5)
-- Once.CCC.Codegen.PushCheck.At.owedI
d_owedI_814 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedI_814 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_imp_124
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_falls'45'k_256
               (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_194 (coe v4)))
            (coe
               MAlonzo.Code.Data.Bool.Base.d_not_22
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.du_clears_228
                  (coe v4))))
         (coe
            du_imp_124 (coe du_O_616 v2 v3)
            (coe du_O_616 v2 (addInt (coe (1 :: Integer)) (coe v3)))))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            d_owedJ_802 (coe v0) (coe v1) (coe v2) (coe v3)
            (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_194 (coe v4)))
         (coe d_owedX_790 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)))
-- Once.CCC.Codegen.PushCheck.At.bumpT
d_bumpT_820 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 -> Maybe Integer -> Integer -> Bool
d_bumpT_820 ~v0 ~v1 v2 v3 v4 = du_bumpT_820 v2 v3 v4
du_bumpT_820 :: T_Tables_580 -> Maybe Integer -> Integer -> Bool
du_bumpT_820 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe du_imp_124 (coe du_B_614 v0 v3) (coe du_B_614 v0 v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.bumpJ
d_bumpJ_826 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
d_bumpJ_826 v0 v1 v2 v3 v4
  = let v5 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'jump_154 v6
           -> coe
                du_bumpT_820 (coe v2)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                   (coe v1) (coe v6))
                (coe v3)
         MAlonzo.Code.Once.CCC.Codegen.StackDepth.C_k'45'branch_156 v6
           -> coe
                du_bumpT_820 (coe v2)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
                   (coe v1) (coe v6))
                (coe v3)
         _ -> coe v5)
-- Once.CCC.Codegen.PushCheck.At.bumpF
d_bumpF_838 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 -> Maybe Integer -> Integer -> Bool
d_bumpF_838 ~v0 ~v1 v2 v3 v4 = du_bumpF_838 v2 v3 v4
du_bumpF_838 :: T_Tables_580 -> Maybe Integer -> Integer -> Bool
du_bumpF_838 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             du_imp_124 (coe du_B_614 v0 v3)
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                   (coe du_C_612 v0 (addInt (coe (1 :: Integer)) (coe v2)))
                   (coe (0 :: Integer)))
                (coe du_B_614 v0 (addInt (coe (1 :: Integer)) (coe v2))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.bumpC
d_bumpC_844 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  Maybe MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Bool
d_bumpC_844 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             du_bumpF_838 (coe v2)
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'fn_300 (coe v0)
                (coe v1) (coe v5))
             (coe v3)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.bumpI
d_bumpI_852 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_bumpI_852 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_imp_124
         (coe
            MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_falls'45'k_256
            (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_194 (coe v4)))
         (coe
            du_imp_124 (coe du_B_614 v2 (addInt (coe (1 :: Integer)) (coe v3)))
            (coe du_B_614 v2 v3)))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            d_bumpJ_826 (coe v0) (coe v1) (coe v2) (coe v3)
            (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_194 (coe v4)))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe du_imp_124 (coe du_isBumpt_422 (coe v4)) (coe du_B_614 v2 v3))
            (coe
               d_bumpC_844 (coe v0) (coe v1) (coe v2) (coe v3)
               (coe du_calleeOf_424 (coe v4)))))
-- Once.CCC.Codegen.PushCheck.At.owedC
d_owedC_858 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedC_858 v0 v1 v2 v3 v4
  = coe
      du_imp_124
      (coe
         MAlonzo.Code.Data.Bool.Base.d_not_22
         (coe du_isOut_166 (coe du_Z_610 v2 v3)))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe d_owedI_814 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
         (coe d_bumpI_852 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)))
-- Once.CCC.Codegen.PushCheck.At.okAt0
d_okAt0_864 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_okAt0_864 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_fallC_658 (coe v2) (coe v3) (coe v4))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            d_jumpC_664 (coe v0) (coe v1) (coe v2) (coe v3)
            (coe MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_194 (coe v4)))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe du_entryC_676 (coe v2) (coe v3) (coe v4))
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8743'__24
               (coe du_outC_682 (coe v2) (coe v3) (coe v4))
               (coe
                  MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                  (coe du_proC_702 (coe v2) (coe v3) (coe v4))
                  (coe d_inC_762 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))))))
-- Once.CCC.Codegen.PushCheck.At.okAt
d_okAt_870 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_okAt_870 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe d_okAt0_864 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
      (coe d_owedC_858 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
-- Once.CCC.Codegen.PushCheck.At.jumpS
d_jumpS_884 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jumpS_884 = erased
-- Once.CCC.Codegen.PushCheck.At.proS
d_proS_964 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_46
d_proS_964 ~v0 ~v1 v2 v3 v4 ~v5 = du_proS_964 v2 v3 v4
du_proS_964 ::
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_46
du_proS_964 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v3
        -> case coe v3 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v4 v5
               -> coe
                    MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_pro'45'entry_54
                    (coe du_leb_150 (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3784 v3
        -> coe
             seq (coe v3)
             (coe
                du_or_984
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                   (coe
                      du__'61''61'Z__158
                      (coe du_Z_610 v0 (addInt (coe (1 :: Integer)) (coe v1)))
                      (coe MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22))
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                      (coe du_C_612 v0 (addInt (coe (1 :: Integer)) (coe v1)))
                      (coe (0 :: Integer)))))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v3
        -> coe
             seq (coe v3)
             (coe
                MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_pro'45'lroom_60
                (coe
                   du_leb_150
                   (coe du_C_612 v0 (addInt (coe (1 :: Integer)) (coe v1)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At._.or
d_or_984 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_46
d_or_984 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 = du_or_984 v5
du_or_984 ::
  Bool -> MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_46
du_or_984 v0
  = if coe v0
      then coe
             MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_pro'45'room_56
      else coe
             MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_pro'45'open_62
-- Once.CCC.Codegen.PushCheck.At._._.h′
d_h'8242'_994 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_h'8242'_994 = erased
-- Once.CCC.Codegen.PushCheck.At.plain
d_plain_1070 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_plain_1070 ~v0 ~v1 v2 v3 ~v4 ~v5 = du_plain_1070 v2 v3
du_plain_1070 ::
  T_Tables_580 -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_plain_1070 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
      (coe
         du_leb_150
         (coe du_C_612 v0 (addInt (coe (1 :: Integer)) (coe v1))))
-- Once.CCC.Codegen.PushCheck.At.r0-ok
d_r0'45'ok_1082 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r0'45'ok_1082 = erased
-- Once.CCC.Codegen.PushCheck.At.inS
d_inS_1088 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_inS_1088 v0 ~v1 v2 v3 v4 ~v5 = du_inS_1088 v0 v2 v3 v4
du_inS_1088 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  AgdaAny
du_inS_1088 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3762 v4 v5
        -> coe du_plain_1070 (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3764 v4 v5
        -> coe du_plain_1070 (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3766
        -> coe du_plain_1070 (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3772 v4 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_leb_150
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.StackDepth.du_sigop'45'need_70
                   (coe
                      MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'rooms_182 (coe v0))
                   (coe v6)))
             (coe
                du_leb_150
                (coe du_C_612 v1 (addInt (coe (1 :: Integer)) (coe v2))))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3774
        -> coe du_plain_1070 (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3776 v4 v5
        -> coe du_plain_1070 (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3778 v4
        -> coe du_plain_1070 (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3670 v5
               -> coe du_plain_1070 (coe v1) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3672 v5
               -> coe (\ v6 v7 -> coe du_cl'45'ok_650 (coe v1) (coe v6))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3674 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe (\ v6 v7 -> coe du_cl'45'ok_650 (coe v1) (coe v6)))
                    (coe
                       du_leb_150
                       (coe du_C_612 v1 (addInt (coe (1 :: Integer)) (coe v2))))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3676 v5 v6 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe (\ v8 v9 -> coe du_cl'45'ok_650 (coe v1) (coe v8)))
                    (coe
                       du_leb_150
                       (coe du_C_612 v1 (addInt (coe (1 :: Integer)) (coe v2))))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v5 v6
               -> coe du_plain_1070 (coe v1) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3680 v5
               -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3682 v5
               -> coe du_plain_1070 (coe v1) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3684 v5 v6
               -> coe du_plain_1070 (coe v1) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3686
               -> coe du_plain_1070 (coe v1) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3688 v5 -> erased
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3690 v5
               -> coe
                    du_leb_150 (coe du_C_612 v1 (addInt (coe (1 :: Integer)) (coe v2)))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3692 v5 v6
               -> erased
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3694 v5
               -> coe
                    du_leb_150
                    (coe
                       addInt (coe (1 :: Integer))
                       (coe du_C_612 v1 (addInt (coe (1 :: Integer)) (coe v2))))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3696 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe du_leb_150 (coe (1 :: Integer)))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          du_leb_150
                          (coe du_C_612 v1 (addInt (coe (1 :: Integer)) (coe v2))))
                       (coe
                          (\ v6 v7 ->
                             coe
                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                               (coe
                                  MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
                                  (coe du_cl'45'ok_650 (coe v1) (coe v6))))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3782 v4
        -> coe du_plain_1070 (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3784 v4
        -> coe
             seq (coe v4)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                (coe
                   du_leb_150
                   (coe du_C_612 v1 (addInt (coe (1 :: Integer)) (coe v2)))))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3786 v4 v5 v6
        -> coe du_plain_1070 (coe v1) (coe v2)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_914 v5 v6
               -> coe du_plain_1070 (coe v1) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'give_916 v5 v6
               -> coe du_plain_1070 (coe v1) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_918 v5 v6
               -> coe du_plain_1070 (coe v1) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v5 v6
               -> erased
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_922
               -> coe
                    du_leb_150 (coe du_C_612 v1 (addInt (coe (1 :: Integer)) (coe v2)))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v5
               -> coe
                    du_leb_150 (coe du_C_612 v1 (addInt (coe (1 :: Integer)) (coe v2)))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'link_926 v5 v6
               -> coe du_plain_1070 (coe v1) (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'next_928 v5 v6
               -> coe du_plain_1070 (coe v1) (coe v2)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.owedJS
d_owedJS_1320 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_owedJS_1320 = erased
-- Once.CCC.Codegen.PushCheck.At.owedXS
d_owedXS_1346 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_owedXS_1346 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_owedXS_1346 v4 v5
du_owedXS_1346 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
du_owedXS_1346 v0 v1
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
               -> erased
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
d_owedS_1428 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_owedS_1428 ~v0 ~v1 ~v2 ~v3 v4 ~v5 = du_owedS_1428 v4
du_owedS_1428 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_owedS_1428 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
         (coe du_owedXS_1346 (coe v0) erased))
-- Once.CCC.Codegen.PushCheck.At._.∧-intro
d_'8743''45'intro_1444 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'intro_1444 = erased
-- Once.CCC.Codegen.PushCheck.At._.not-f
d_not'45'f_1448 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_not'45'f_1448 = erased
-- Once.CCC.Codegen.PushCheck.At.bumpTS
d_bumpTS_1460 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bumpTS_1460 = erased
-- Once.CCC.Codegen.PushCheck.At.bumpJS
d_bumpJS_1476 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bumpJS_1476 = erased
-- Once.CCC.Codegen.PushCheck.At.bumpFS
d_bumpFS_1504 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bumpFS_1504 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 = du_bumpFS_1504
du_bumpFS_1504 :: MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bumpFS_1504
  = coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased
-- Once.CCC.Codegen.PushCheck.At.bumpS
d_bumpS_1520 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bumpS_1520 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_bumpS_1520
du_bumpS_1520 :: MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bumpS_1520
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
            (coe (\ v0 v1 v2 v3 v4 -> coe du_bumpFS_1504))))
-- Once.CCC.Codegen.PushCheck.At._.h₂
d_h'8322'_1532 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_h'8322'_1532 = erased
-- Once.CCC.Codegen.PushCheck.At._.h₃
d_h'8323'_1534 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_h'8323'_1534 = erased
-- Once.CCC.Codegen.PushCheck.At.allFrom
d_allFrom_1554 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_allFrom_1554 ~v0 ~v1 ~v2 v3 v4 v5 = du_allFrom_1554 v3 v4 v5
du_allFrom_1554 ::
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_allFrom_1554 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24 (coe v0 v1 v3)
             (coe
                du_allFrom_1554 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.At.allFrom-at
d_allFrom'45'at_1578 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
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
d_allFrom'45'at_1578 = erased
-- Once.CCC.Codegen.PushCheck.pushOK?
d_pushOK'63'_1622 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_pushOK'63'_1622 v0 v1
  = coe
      d_okAll_1630 (coe v0) (coe v1)
      (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._.okAll
d_okAll_1630 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 -> Bool
d_okAll_1630 v0 v1 v2
  = coe
      du_allFrom_1554 (coe d_okAt_870 (coe v0) (coe v1) (coe v2))
      (coe (0 :: Integer)) (coe v1)
-- Once.CCC.Codegen.PushCheck.pushCert
d_pushCert_1636 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_296
d_pushCert_1636 v0 v1 ~v2 = du_pushCert_1636 v0 v1
du_pushCert_1636 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_PushCert_296
du_pushCert_1636 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_constructor_344
      (coe du_Z_610 (coe d_tablesOf_600 (coe v0) (coe v1)))
      (coe du_C_612 (coe d_tablesOf_600 (coe v0) (coe v1)))
      (coe
         MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_constructor_226
         (\ v2 v3 v4 v5 ->
            coe
              du_notIn'45'ok_188
              (coe du_Z_610 (d_tablesOf_600 (coe v0) (coe v1)) v2))
         (\ v2 v3 v4 v5 -> coe du_out'45'i_1878)
         (\ v2 v3 v4 v5 ->
            coe
              du_proS_964 (coe d_tablesOf_600 (coe v0) (coe v1)) (coe v2)
              (coe v3))
         (\ v2 v3 v4 v5 ->
            coe
              du_inS_1088 (coe v0) (coe d_tablesOf_600 (coe v0) (coe v1))
              (coe v2) (coe v3)))
      (coe du_O_616 (coe d_tablesOf_600 (coe v0) (coe v1)))
      (coe (\ v2 v3 v4 v5 -> coe du_owedS_1428 (coe v3)))
      (coe du_B_614 (coe d_tablesOf_600 (coe v0) (coe v1)))
      (coe (\ v2 v3 v4 v5 -> coe du_bumpS_1520))
-- Once.CCC.Codegen.PushCheck._._.B
d_B_1648 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer -> Bool
d_B_1648 v0 v1 ~v2 = du_B_1648 v0 v1
du_B_1648 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> Bool
du_B_1648 v0 v1
  = coe du_B_614 (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.C
d_C_1650 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> Integer
d_C_1650 v0 v1 ~v2 = du_C_1650 v0 v1
du_C_1650 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> Integer
du_C_1650 v0 v1
  = coe du_C_612 (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.O
d_O_1652 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer -> Bool
d_O_1652 v0 v1 ~v2 = du_O_1652 v0 v1
du_O_1652 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> Bool
du_O_1652 v0 v1
  = coe du_O_616 (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.Z
d_Z_1654 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
d_Z_1654 v0 v1 ~v2 = du_Z_1654 v0 v1
du_Z_1654 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
du_Z_1654 v0 v1
  = coe du_Z_610 (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.allFrom
d_allFrom_1656 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_allFrom_1656 ~v0 ~v1 ~v2 = du_allFrom_1656
du_allFrom_1656 ::
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_allFrom_1656 = coe du_allFrom_1554
-- Once.CCC.Codegen.PushCheck._._.allFrom-at
d_allFrom'45'at_1658 ::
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
d_allFrom'45'at_1658 = erased
-- Once.CCC.Codegen.PushCheck._._.bumpC
d_bumpC_1660 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Maybe MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Bool
d_bumpC_1660 v0 v1 ~v2 = du_bumpC_1660 v0 v1
du_bumpC_1660 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  Maybe MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Bool
du_bumpC_1660 v0 v1
  = coe
      d_bumpC_844 (coe v0) (coe v1)
      (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.bumpF
d_bumpF_1662 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer -> Integer -> Bool
d_bumpF_1662 v0 v1 ~v2 = du_bumpF_1662 v0 v1
du_bumpF_1662 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer -> Integer -> Bool
du_bumpF_1662 v0 v1
  = coe du_bumpF_838 (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.bumpFS
d_bumpFS_1664 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bumpFS_1664 ~v0 ~v1 ~v2 = du_bumpFS_1664
du_bumpFS_1664 ::
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bumpFS_1664 v0 v1 v2 v3 v4 v5 = coe du_bumpFS_1504
-- Once.CCC.Codegen.PushCheck._._.bumpI
d_bumpI_1666 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_bumpI_1666 v0 v1 ~v2 = du_bumpI_1666 v0 v1
du_bumpI_1666 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_bumpI_1666 v0 v1
  = coe
      d_bumpI_852 (coe v0) (coe v1)
      (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.bumpJ
d_bumpJ_1668 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
d_bumpJ_1668 v0 v1 ~v2 = du_bumpJ_1668 v0 v1
du_bumpJ_1668 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
du_bumpJ_1668 v0 v1
  = coe
      d_bumpJ_826 (coe v0) (coe v1)
      (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.bumpJS
d_bumpJS_1670 ::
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
d_bumpJS_1670 = erased
-- Once.CCC.Codegen.PushCheck._._.bumpS
d_bumpS_1672 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bumpS_1672 ~v0 ~v1 ~v2 = du_bumpS_1672
du_bumpS_1672 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bumpS_1672 v0 v1 v2 = coe du_bumpS_1520
-- Once.CCC.Codegen.PushCheck._._.bumpT
d_bumpT_1674 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer -> Integer -> Bool
d_bumpT_1674 v0 v1 ~v2 = du_bumpT_1674 v0 v1
du_bumpT_1674 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer -> Integer -> Bool
du_bumpT_1674 v0 v1
  = coe du_bumpT_820 (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.bumpTS
d_bumpTS_1676 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bumpTS_1676 = erased
-- Once.CCC.Codegen.PushCheck._._.cl
d_cl_1678 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer -> Integer -> Bool
d_cl_1678 v0 v1 ~v2 = du_cl_1678 v0 v1
du_cl_1678 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer -> Integer -> Bool
du_cl_1678 v0 v1
  = coe du_cl_638 (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.cl-ok
d_cl'45'ok_1680 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_cl'45'ok_1680 v0 v1 ~v2 = du_cl'45'ok_1680 v0 v1
du_cl'45'ok_1680 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_cl'45'ok_1680 v0 v1 v2 v3 v4 v5 v6
  = coe du_cl'45'ok_650 (coe d_tablesOf_600 (coe v0) (coe v1)) v3
-- Once.CCC.Codegen.PushCheck._._.entryC
d_entryC_1682 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_entryC_1682 v0 v1 ~v2 = du_entryC_1682 v0 v1
du_entryC_1682 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_entryC_1682 v0 v1
  = coe du_entryC_676 (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.fallC
d_fallC_1684 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_fallC_1684 v0 v1 ~v2 = du_fallC_1684 v0 v1
du_fallC_1684 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_fallC_1684 v0 v1
  = coe du_fallC_658 (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.inC
d_inC_1686 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_inC_1686 v0 v1 ~v2 = du_inC_1686 v0 v1
du_inC_1686 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_inC_1686 v0 v1
  = coe
      d_inC_762 (coe v0) (coe v1) (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.inI
d_inI_1688 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_inI_1688 v0 v1 ~v2 = du_inI_1688 v0 v1
du_inI_1688 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_inI_1688 v0 v1
  = coe
      d_inI_712 (coe v0) (coe v1) (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.inS
d_inS_1690 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_inS_1690 v0 v1 ~v2 = du_inS_1690 v0 v1
du_inS_1690 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
du_inS_1690 v0 v1 v2 v3 v4
  = coe
      du_inS_1088 (coe v0) (coe d_tablesOf_600 (coe v0) (coe v1)) v2 v3
-- Once.CCC.Codegen.PushCheck._._.jt
d_jt_1692 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_jt_1692 v0 v1 ~v2 = du_jt_1692 v0 v1
du_jt_1692 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_jt_1692 v0 v1
  = coe du_jt_618 (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.jt-ok
d_jt'45'ok_1694 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jt'45'ok_1694 = erased
-- Once.CCC.Codegen.PushCheck._._.jumpC
d_jumpC_1696 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
d_jumpC_1696 v0 v1 ~v2 = du_jumpC_1696 v0 v1
du_jumpC_1696 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
du_jumpC_1696 v0 v1
  = coe
      d_jumpC_664 (coe v0) (coe v1)
      (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.jumpS
d_jumpS_1698 ::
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
d_jumpS_1698 = erased
-- Once.CCC.Codegen.PushCheck._._.keepsC
d_keepsC_1700 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer -> Bool
d_keepsC_1700 v0 v1 ~v2 = du_keepsC_1700 v0 v1
du_keepsC_1700 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer -> Bool
du_keepsC_1700 v0 v1
  = coe du_keepsC_708 (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.okAt
d_okAt_1702 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_okAt_1702 v0 v1 ~v2 = du_okAt_1702 v0 v1
du_okAt_1702 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_okAt_1702 v0 v1
  = coe
      d_okAt_870 (coe v0) (coe v1) (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.okAt0
d_okAt0_1704 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_okAt0_1704 v0 v1 ~v2 = du_okAt0_1704 v0 v1
du_okAt0_1704 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_okAt0_1704 v0 v1
  = coe
      d_okAt0_864 (coe v0) (coe v1)
      (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.ot
d_ot_1706 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer -> Bool -> Bool
d_ot_1706 v0 v1 ~v2 = du_ot_1706 v0 v1
du_ot_1706 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Maybe Integer -> Bool -> Bool
du_ot_1706 v0 v1
  = coe du_ot_768 (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.ot-ok
d_ot'45'ok_1708 ::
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
d_ot'45'ok_1708 = erased
-- Once.CCC.Codegen.PushCheck._._.outC
d_outC_1710 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_outC_1710 v0 v1 ~v2 = du_outC_1710 v0 v1
du_outC_1710 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_outC_1710 v0 v1
  = coe du_outC_682 (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.owedC
d_owedC_1712 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedC_1712 v0 v1 ~v2 = du_owedC_1712 v0 v1
du_owedC_1712 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_owedC_1712 v0 v1
  = coe
      d_owedC_858 (coe v0) (coe v1)
      (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.owedI
d_owedI_1714 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedI_1714 v0 v1 ~v2 = du_owedI_1714 v0 v1
du_owedI_1714 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_owedI_1714 v0 v1
  = coe
      d_owedI_814 (coe v0) (coe v1)
      (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.owedJ
d_owedJ_1716 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
d_owedJ_1716 v0 v1 ~v2 = du_owedJ_1716 v0 v1
du_owedJ_1716 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
du_owedJ_1716 v0 v1
  = coe
      d_owedJ_802 (coe v0) (coe v1)
      (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.owedJS
d_owedJS_1718 ::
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
d_owedJS_1718 = erased
-- Once.CCC.Codegen.PushCheck._._.owedS
d_owedS_1720 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_owedS_1720 ~v0 ~v1 ~v2 = du_owedS_1720
du_owedS_1720 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_owedS_1720 v0 v1 v2 = coe du_owedS_1428 v1
-- Once.CCC.Codegen.PushCheck._._.owedX
d_owedX_1722 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedX_1722 v0 v1 ~v2 = du_owedX_1722 v0 v1
du_owedX_1722 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_owedX_1722 v0 v1
  = coe
      d_owedX_790 (coe v0) (coe v1)
      (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.owedXS
d_owedXS_1724 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_owedXS_1724 ~v0 ~v1 ~v2 = du_owedXS_1724
du_owedXS_1724 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
du_owedXS_1724 v0 v1 v2 = coe du_owedXS_1346 v1 v2
-- Once.CCC.Codegen.PushCheck._._.proC
d_proC_1726 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_proC_1726 v0 v1 ~v2 = du_proC_1726 v0 v1
du_proC_1726 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_proC_1726 v0 v1
  = coe du_proC_702 (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.proI
d_proI_1728 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_proI_1728 v0 v1 ~v2 = du_proI_1728 v0 v1
du_proI_1728 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_proI_1728 v0 v1
  = coe du_proI_688 (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._._.proS
d_proS_1730 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_46
d_proS_1730 v0 v1 ~v2 = du_proS_1730 v0 v1
du_proS_1730 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_46
du_proS_1730 v0 v1 v2 v3 v4
  = coe du_proS_964 (coe d_tablesOf_600 (coe v0) (coe v1)) v2 v3
-- Once.CCC.Codegen.PushCheck._.at′
d_at'8242'_1736 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_at'8242'_1736 = erased
-- Once.CCC.Codegen.PushCheck._.at
d_at_1748 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_at_1748 = erased
-- Once.CCC.Codegen.PushCheck._.ow
d_ow_1760 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ow_1760 = erased
-- Once.CCC.Codegen.PushCheck._.not-out
d_not'45'out_1770 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_not'45'out_1770 = erased
-- Once.CCC.Codegen.PushCheck._.fall
d_fall_1778 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fall_1778 = erased
-- Once.CCC.Codegen.PushCheck._.rest
d_rest_1790 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rest_1790 = erased
-- Once.CCC.Codegen.PushCheck._.entry
d_entry_1802 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_entry_1802 = erased
-- Once.CCC.Codegen.PushCheck._.rest2
d_rest2_1814 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rest2_1814 = erased
-- Once.CCC.Codegen.PushCheck._.outc
d_outc_1826 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_outc_1826 = erased
-- Once.CCC.Codegen.PushCheck._.pro
d_pro_1838 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pro_1838 = erased
-- Once.CCC.Codegen.PushCheck._.in′
d_in'8242'_1850 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_in'8242'_1850 = erased
-- Once.CCC.Codegen.PushCheck._.fl-pre
d_fl'45'pre_1862 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fl'45'pre_1862 = erased
-- Once.CCC.Codegen.PushCheck._.out-i
d_out'45'i_1878 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_out'45'i_1878 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_out'45'i_1878
du_out'45'i_1878 :: MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_out'45'i_1878
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe (\ v0 v1 -> coe du_t'8802'f_144)) erased
-- Once.CCC.Codegen.PushCheck._._.both
d_both_1892 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_both_1892 = erased
-- Once.CCC.Codegen.PushCheck.showN
d_showN_1970 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showN_1970 ~v0 = du_showN_1970
du_showN_1970 ::
  Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_showN_1970 = coe MAlonzo.Code.Data.Nat.Show.d_show_56
-- Once.CCC.Codegen.PushCheck.showZ
d_showZ_1972 ::
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_showZ_1972 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'out_20
        -> coe ("out" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'pro_22
        -> coe ("pro" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.C_z'45'in_24
        -> coe ("in" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.tagC
d_tagC_1974 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_3668 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_tagC_1974 ~v0 v1 = du_tagC_1974 v1
du_tagC_1974 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_FlatCtrl_3668 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_tagC_1974 v0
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
             ("entry/" :: Data.Text.Text) (coe du_showN_1970 v2)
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
d_tagL_1986 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_912 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_tagL_1986 ~v0 v1 = du_tagL_1986 v1
du_tagL_1986 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ListOp_912 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_tagL_1986 v0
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
             ("l-room/" :: Data.Text.Text) (coe du_showN_1970 v1)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'link_926 v1 v2
        -> coe ("l-link" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'next_928 v1 v2
        -> coe ("l-next" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.tagI
d_tagI_1990 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_tagI_1990 ~v0 v1 = du_tagI_1990 v1
du_tagI_1990 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_tagI_1990 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3762 v1 v2
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             ("load/" :: Data.Text.Text) (coe du_tagS_1998 (coe v1))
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
        -> coe du_tagC_1974 (coe v1)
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
                       (coe du_showN_1970 v2)
                       (coe
                          MAlonzo.Code.Data.String.Base.d__'43''43'__20
                          ("," :: Data.Text.Text) (coe du_showN_1970 v3)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3786 v1 v2 v3
        -> coe ("free-chain" :: Data.Text.Text)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v1
        -> coe du_tagL_1986 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck._.tagS
d_tagS_1998 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3740 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3740 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_tagS_1998 ~v0 ~v1 ~v2 v3 = du_tagS_1998 v3
du_tagS_1998 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3740 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_tagS_1998 v0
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
d_yn1_2008 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_yn1_2008 ~v0 v1 v2 = du_yn1_2008 v1 v2
du_yn1_2008 ::
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_yn1_2008 v0 v1
  = if coe v0
      then coe ("" :: Data.Text.Text)
      else coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (" " :: Data.Text.Text) v1
-- Once.CCC.Codegen.PushCheck.around
d_around_2012 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_around_2012 ~v0 v1 v2 v3 v4 = du_around_2012 v1 v2 v3 v4
du_around_2012 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.String.T_String_6
du_around_2012 v0 v1 v2 v3
  = case coe v3 of
      0 -> coe ("" :: Data.Text.Text)
      _ -> let v4 = subInt (coe v3) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe
                   du_at_2032 (coe v1) (coe v2)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.Flat.du_fetch_306 (coe v0) (coe v2)))
                (coe
                   du_around_2012 (coe v0) (coe v1)
                   (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v4)))
-- Once.CCC.Codegen.PushCheck._.at
d_at_2032 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_at_2032 ~v0 ~v1 v2 v3 ~v4 v5 = du_at_2032 v2 v3 v5
du_at_2032 ::
  T_Tables_580 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
du_at_2032 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Data.String.Base.d__'43''43'__20
             (" [" :: Data.Text.Text)
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                (coe du_showN_1970 v1)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (" " :: Data.Text.Text)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (coe du_tagI_1990 (coe v3))
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (" " :: Data.Text.Text)
                         (coe
                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                            (d_showZ_1972 (coe du_Z_610 v0 v1))
                            (coe
                               MAlonzo.Code.Data.String.Base.d__'43''43'__20
                               (" c" :: Data.Text.Text)
                               (coe
                                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                  (coe du_showN_1970 (coe du_C_612 v0 v1))
                                  ("]" :: Data.Text.Text))))))))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe ("" :: Data.Text.Text)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushCheck.pushWhy
d_pushWhy_2036 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_pushWhy_2036 v0 v1
  = coe
      d_why_2044 (coe v0) (coe v1) (coe d_tablesOf_600 (coe v0) (coe v1))
-- Once.CCC.Codegen.PushCheck._.why
d_why_2044 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 -> MAlonzo.Code.Agda.Builtin.String.T_String_6
d_why_2044 v0 v1 v2
  = coe
      d_go_2138 (coe v0) (coe v1) (coe v2) (coe (0 :: Integer)) (coe v1)
-- Once.CCC.Codegen.PushCheck._._._.B
d_B_2054 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 -> Integer -> Bool
d_B_2054 ~v0 ~v1 v2 = du_B_2054 v2
du_B_2054 :: T_Tables_580 -> Integer -> Bool
du_B_2054 v0 = coe du_B_614 (coe v0)
-- Once.CCC.Codegen.PushCheck._._._.C
d_C_2056 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 -> Integer -> Integer
d_C_2056 ~v0 ~v1 v2 = du_C_2056 v2
du_C_2056 :: T_Tables_580 -> Integer -> Integer
du_C_2056 v0 = coe du_C_612 (coe v0)
-- Once.CCC.Codegen.PushCheck._._._.O
d_O_2058 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 -> Integer -> Bool
d_O_2058 ~v0 ~v1 v2 = du_O_2058 v2
du_O_2058 :: T_Tables_580 -> Integer -> Bool
du_O_2058 v0 = coe du_O_616 (coe v0)
-- Once.CCC.Codegen.PushCheck._._._.Z
d_Z_2060 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer -> MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
d_Z_2060 ~v0 ~v1 v2 = du_Z_2060 v2
du_Z_2060 ::
  T_Tables_580 ->
  Integer -> MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18
du_Z_2060 v0 = coe du_Z_610 (coe v0)
-- Once.CCC.Codegen.PushCheck._._._.allFrom
d_allFrom_2062 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_allFrom_2062 ~v0 ~v1 ~v2 = du_allFrom_2062
du_allFrom_2062 ::
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
   Bool) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_allFrom_2062 = coe du_allFrom_1554
-- Once.CCC.Codegen.PushCheck._._._.allFrom-at
d_allFrom'45'at_2064 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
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
d_allFrom'45'at_2064 = erased
-- Once.CCC.Codegen.PushCheck._._._.bumpC
d_bumpC_2066 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  Maybe MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Bool
d_bumpC_2066 v0 v1 v2 = coe d_bumpC_844 (coe v0) (coe v1) (coe v2)
-- Once.CCC.Codegen.PushCheck._._._.bumpF
d_bumpF_2068 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 -> Maybe Integer -> Integer -> Bool
d_bumpF_2068 ~v0 ~v1 v2 = du_bumpF_2068 v2
du_bumpF_2068 :: T_Tables_580 -> Maybe Integer -> Integer -> Bool
du_bumpF_2068 v0 = coe du_bumpF_838 (coe v0)
-- Once.CCC.Codegen.PushCheck._._._.bumpFS
d_bumpFS_2070 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bumpFS_2070 ~v0 ~v1 ~v2 = du_bumpFS_2070
du_bumpFS_2070 ::
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bumpFS_2070 v0 v1 v2 v3 v4 v5 = coe du_bumpFS_1504
-- Once.CCC.Codegen.PushCheck._._._.bumpI
d_bumpI_2072 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_bumpI_2072 v0 v1 v2 = coe d_bumpI_852 (coe v0) (coe v1) (coe v2)
-- Once.CCC.Codegen.PushCheck._._._.bumpJ
d_bumpJ_2074 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
d_bumpJ_2074 v0 v1 v2 = coe d_bumpJ_826 (coe v0) (coe v1) (coe v2)
-- Once.CCC.Codegen.PushCheck._._._.bumpJS
d_bumpJS_2076 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bumpJS_2076 = erased
-- Once.CCC.Codegen.PushCheck._._._.bumpS
d_bumpS_2078 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bumpS_2078 ~v0 ~v1 ~v2 = du_bumpS_2078
du_bumpS_2078 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bumpS_2078 v0 v1 v2 = coe du_bumpS_1520
-- Once.CCC.Codegen.PushCheck._._._.bumpT
d_bumpT_2080 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 -> Maybe Integer -> Integer -> Bool
d_bumpT_2080 ~v0 ~v1 v2 = du_bumpT_2080 v2
du_bumpT_2080 :: T_Tables_580 -> Maybe Integer -> Integer -> Bool
du_bumpT_2080 v0 = coe du_bumpT_820 (coe v0)
-- Once.CCC.Codegen.PushCheck._._._.bumpTS
d_bumpTS_2082 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bumpTS_2082 = erased
-- Once.CCC.Codegen.PushCheck._._._.cl
d_cl_2084 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 -> Maybe Integer -> Integer -> Bool
d_cl_2084 ~v0 ~v1 v2 = du_cl_2084 v2
du_cl_2084 :: T_Tables_580 -> Maybe Integer -> Integer -> Bool
du_cl_2084 v0 = coe du_cl_638 (coe v0)
-- Once.CCC.Codegen.PushCheck._._._.cl-ok
d_cl'45'ok_2086 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_cl'45'ok_2086 ~v0 ~v1 v2 = du_cl'45'ok_2086 v2
du_cl'45'ok_2086 ::
  T_Tables_580 ->
  Maybe Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_cl'45'ok_2086 v0 v1 v2 v3 v4 v5
  = coe du_cl'45'ok_650 (coe v0) v2
-- Once.CCC.Codegen.PushCheck._._._.entryC
d_entryC_2088 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_entryC_2088 ~v0 ~v1 v2 = du_entryC_2088 v2
du_entryC_2088 ::
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_entryC_2088 v0 = coe du_entryC_676 (coe v0)
-- Once.CCC.Codegen.PushCheck._._._.fallC
d_fallC_2090 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_fallC_2090 ~v0 ~v1 v2 = du_fallC_2090 v2
du_fallC_2090 ::
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_fallC_2090 v0 = coe du_fallC_658 (coe v0)
-- Once.CCC.Codegen.PushCheck._._._.inC
d_inC_2092 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_inC_2092 v0 v1 v2 = coe d_inC_762 (coe v0) (coe v1) (coe v2)
-- Once.CCC.Codegen.PushCheck._._._.inI
d_inI_2094 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_inI_2094 v0 v1 v2 = coe d_inI_712 (coe v0) (coe v1) (coe v2)
-- Once.CCC.Codegen.PushCheck._._._.inS
d_inS_2096 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_inS_2096 v0 ~v1 v2 = du_inS_2096 v0 v2
du_inS_2096 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
du_inS_2096 v0 v1 v2 v3 v4
  = coe du_inS_1088 (coe v0) (coe v1) v2 v3
-- Once.CCC.Codegen.PushCheck._._._.jt
d_jt_2098 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
d_jt_2098 ~v0 ~v1 v2 = du_jt_2098 v2
du_jt_2098 ::
  T_Tables_580 ->
  Maybe Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 -> Bool
du_jt_2098 v0 = coe du_jt_618 (coe v0)
-- Once.CCC.Codegen.PushCheck._._._.jt-ok
d_jt'45'ok_2100 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Maybe Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jt'45'ok_2100 = erased
-- Once.CCC.Codegen.PushCheck._._._.jumpC
d_jumpC_2102 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
d_jumpC_2102 v0 v1 v2 = coe d_jumpC_664 (coe v0) (coe v1) (coe v2)
-- Once.CCC.Codegen.PushCheck._._._.jumpS
d_jumpS_2104 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_jumpS_2104 = erased
-- Once.CCC.Codegen.PushCheck._._._.keepsC
d_keepsC_2106 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 -> Integer -> Bool
d_keepsC_2106 ~v0 ~v1 v2 = du_keepsC_2106 v2
du_keepsC_2106 :: T_Tables_580 -> Integer -> Bool
du_keepsC_2106 v0 = coe du_keepsC_708 (coe v0)
-- Once.CCC.Codegen.PushCheck._._._.okAt
d_okAt_2108 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_okAt_2108 v0 v1 v2 = coe d_okAt_870 (coe v0) (coe v1) (coe v2)
-- Once.CCC.Codegen.PushCheck._._._.okAt0
d_okAt0_2110 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_okAt0_2110 v0 v1 v2 = coe d_okAt0_864 (coe v0) (coe v1) (coe v2)
-- Once.CCC.Codegen.PushCheck._._._.ot
d_ot_2112 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 -> Maybe Integer -> Bool -> Bool
d_ot_2112 ~v0 ~v1 v2 = du_ot_2112 v2
du_ot_2112 :: T_Tables_580 -> Maybe Integer -> Bool -> Bool
du_ot_2112 v0 = coe du_ot_768 (coe v0)
-- Once.CCC.Codegen.PushCheck._._._.ot-ok
d_ot'45'ok_2114 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Maybe Integer ->
  Integer ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ot'45'ok_2114 = erased
-- Once.CCC.Codegen.PushCheck._._._.outC
d_outC_2116 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_outC_2116 ~v0 ~v1 v2 = du_outC_2116 v2
du_outC_2116 ::
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_outC_2116 v0 = coe du_outC_682 (coe v0)
-- Once.CCC.Codegen.PushCheck._._._.owedC
d_owedC_2118 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedC_2118 v0 v1 v2 = coe d_owedC_858 (coe v0) (coe v1) (coe v2)
-- Once.CCC.Codegen.PushCheck._._._.owedI
d_owedI_2120 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedI_2120 v0 v1 v2 = coe d_owedI_814 (coe v0) (coe v1) (coe v2)
-- Once.CCC.Codegen.PushCheck._._._.owedJ
d_owedJ_2122 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 -> Bool
d_owedJ_2122 v0 v1 v2 = coe d_owedJ_802 (coe v0) (coe v1) (coe v2)
-- Once.CCC.Codegen.PushCheck._._._.owedJS
d_owedJS_2124 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.StackDepth.T_Kind_142 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_owedJS_2124 = erased
-- Once.CCC.Codegen.PushCheck._._._.owedS
d_owedS_2126 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_owedS_2126 ~v0 ~v1 ~v2 = du_owedS_2126
du_owedS_2126 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_owedS_2126 v0 v1 v2 = coe du_owedS_1428 v1
-- Once.CCC.Codegen.PushCheck._._._.owedX
d_owedX_2128 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_owedX_2128 v0 v1 v2 = coe d_owedX_790 (coe v0) (coe v1) (coe v2)
-- Once.CCC.Codegen.PushCheck._._._.owedXS
d_owedXS_2130 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_owedXS_2130 ~v0 ~v1 ~v2 = du_owedXS_2130
du_owedXS_2130 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
du_owedXS_2130 v0 v1 v2 = coe du_owedXS_1346 v1 v2
-- Once.CCC.Codegen.PushCheck._._._.proC
d_proC_2132 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_proC_2132 ~v0 ~v1 v2 = du_proC_2132 v2
du_proC_2132 ::
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_proC_2132 v0 = coe du_proC_702 (coe v0)
-- Once.CCC.Codegen.PushCheck._._._.proI
d_proI_2134 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_proI_2134 ~v0 ~v1 v2 = du_proI_2134 v2
du_proI_2134 ::
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_proI_2134 v0 = coe du_proI_688 (coe v0)
-- Once.CCC.Codegen.PushCheck._._._.proS
d_proS_2136 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_46
d_proS_2136 ~v0 ~v1 v2 = du_proS_2136 v2
du_proS_2136 ::
  T_Tables_580 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones.T_ProI_46
du_proS_2136 v0 v1 v2 v3 = coe du_proS_964 (coe v0) v1 v2
-- Once.CCC.Codegen.PushCheck._._.go
d_go_2138 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_Tables_580 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6
d_go_2138 v0 v1 v2 v3 v4
  = case coe v4 of
      [] -> coe ("ok" :: Data.Text.Text)
      (:) v5 v6
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe d_okAt_870 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5))
             (coe
                d_go_2138 (coe v0) (coe v1) (coe v2)
                (coe addInt (coe (1 :: Integer)) (coe v3)) (coe v6))
             (coe
                MAlonzo.Code.Data.String.Base.d__'43''43'__20
                ("pc " :: Data.Text.Text)
                (coe
                   MAlonzo.Code.Data.String.Base.d__'43''43'__20
                   (coe du_showN_1970 v3)
                   (coe
                      MAlonzo.Code.Data.String.Base.d__'43''43'__20
                      (" fails:" :: Data.Text.Text)
                      (coe
                         MAlonzo.Code.Data.String.Base.d__'43''43'__20
                         (coe
                            du_yn1_2008 (coe du_fallC_658 (coe v2) (coe v3) (coe v5))
                            (coe ("fall" :: Data.Text.Text)))
                         (coe
                            MAlonzo.Code.Data.String.Base.d__'43''43'__20
                            (coe
                               du_yn1_2008
                               (coe
                                  d_jumpC_664 (coe v0) (coe v1) (coe v2) (coe v3)
                                  (coe
                                     MAlonzo.Code.Once.CCC.Codegen.StackDepth.d_kind_194 (coe v5)))
                               (coe ("jump" :: Data.Text.Text)))
                            (coe
                               MAlonzo.Code.Data.String.Base.d__'43''43'__20
                               (coe
                                  du_yn1_2008 (coe du_entryC_676 (coe v2) (coe v3) (coe v5))
                                  (coe ("entry" :: Data.Text.Text)))
                               (coe
                                  MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                  (coe
                                     du_yn1_2008 (coe du_outC_682 (coe v2) (coe v3) (coe v5))
                                     (coe ("out" :: Data.Text.Text)))
                                  (coe
                                     MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                     (coe
                                        du_yn1_2008 (coe du_proC_702 (coe v2) (coe v3) (coe v5))
                                        (coe ("pro" :: Data.Text.Text)))
                                     (coe
                                        MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                        (coe
                                           du_yn1_2008
                                           (coe
                                              d_inC_762 (coe v0) (coe v1) (coe v2) (coe v3)
                                              (coe v5))
                                           (coe ("in" :: Data.Text.Text)))
                                        (coe
                                           MAlonzo.Code.Data.String.Base.d__'43''43'__20
                                           (" around:" :: Data.Text.Text)
                                           (coe
                                              du_around_2012 (coe v1) (coe v2)
                                              (coe
                                                 MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22 v3
                                                 (4 :: Integer))
                                              (coe (8 :: Integer)))))))))))))
      _ -> MAlonzo.RTE.mazUnreachableError
