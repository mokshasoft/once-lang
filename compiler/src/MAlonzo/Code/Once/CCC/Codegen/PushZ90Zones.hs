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

module MAlonzo.Code.Once.CCC.Codegen.PushZ90Zones where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.Flat
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore

-- Once.CCC.Codegen.PushZones._.fetch
d_fetch_12 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760
d_fetch_12 ~v0 = du_fetch_12
du_fetch_12 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760
du_fetch_12 = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_fetch_306
-- Once.CCC.Codegen.PushZones._.find-label
d_find'45'label_16 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Maybe Integer
d_find'45'label_16 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
-- Once.CCC.Codegen.PushZones.Zone
d_Zone_18 a0 = ()
data T_Zone_18 = C_z'45'out_20 | C_z'45'pro_22 | C_z'45'in_24
-- Once.CCC.Codegen.PushZones.inZ
d_inZ_26 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Zone_18 -> Bool
d_inZ_26 ~v0 v1 = du_inZ_26 v1
du_inZ_26 :: T_Zone_18 -> Bool
du_inZ_26 v0
  = case coe v0 of
      C_z'45'out_20 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_z'45'pro_22 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      C_z'45'in_24 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushZones.inPlain
d_inPlain_28 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_inPlain_28 ~v0 v1 = du_inPlain_28 v1
du_inPlain_28 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_inPlain_28 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3762 v2 v3
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3742 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3744 v4
                  -> case coe v4 of
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736 v5 v6
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738 v5
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       _ -> coe v1
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_3748 v4 v5
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_3750 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'const_3756 v4 v5 v6
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3764 v2 v3
           -> case coe v3 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736 v4 v5
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3778 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3670 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'link_926 v3 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'next_928 v3 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.PushZones.proShape?
d_proShape'63'_30 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_proShape'63'_30 ~v0 v1 = du_proShape'63'_30 v1
du_proShape'63'_30 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_proShape'63'_30 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v3 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3784 v2
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.PushZones.pushOnly
d_pushOnly_32 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_pushOnly_32 ~v0 v1 = du_pushOnly_32 v1
du_pushOnly_32 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_pushOnly_32 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3688 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3690 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3692 v3 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3694 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3696 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v3 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_922
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.PushZones.isBumpt
d_isBumpt_34 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_isBumpt_34 ~v0 v1 = du_isBumpt_34 v1
du_isBumpt_34 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_isBumpt_34 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v3 v4
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.PushZones.anyBump
d_anyBump_36 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_anyBump_36 ~v0 v1 = du_anyBump_36 v1
du_anyBump_36 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_anyBump_36 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8744'__30
             (coe du_isBumpt_34 (coe v1)) (coe du_anyBump_36 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushZones.anyBump-at
d_anyBump'45'at_50 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_anyBump'45'at_50 = erased
-- Once.CCC.Codegen.PushZones._.ProI
d_ProI_74 a0 a1 a2 a3 a4 a5 = ()
data T_ProI_74
  = C_pro'45'entry_80 | C_pro'45'room_82 |
    C_pro'45'lroom_86 MAlonzo.Code.Data.Nat.Base.T__'8804'__22 |
    C_pro'45'open_88
-- Once.CCC.Codegen.PushZones._.InI
d_InI_90 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> T_Zone_18) ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> ()
d_InI_90 = erased
-- Once.CCC.Codegen.PushZones._.OutI
d_OutI_142 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> T_Zone_18) ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> ()
d_OutI_142 = erased
-- Once.CCC.Codegen.PushZones._.NotProI
d_NotProI_148 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> T_Zone_18) ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> ()
d_NotProI_148 = erased
-- Once.CCC.Codegen.PushZones._.notPro
d_notPro_156 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> T_Zone_18) ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  T_ProI_74 -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_notPro_156 = erased
-- Once.CCC.Codegen.PushZones._.ZoneRules
d_ZoneRules_158 a0 a1 a2 a3 = ()
data T_ZoneRules_158
  = C_constructor_244 (Integer ->
                       MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
                       Integer ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Data.Sum.Base.T__'8846'__30)
                      (Integer ->
                       MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14)
                      (Integer ->
                       MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_ProI_74)
                      (Integer ->
                       MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny)
-- Once.CCC.Codegen.PushZones._.ZoneRules.z-fall
d_z'45'fall_206 ::
  T_ZoneRules_158 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_z'45'fall_206 = erased
-- Once.CCC.Codegen.PushZones._.ZoneRules.z-jump
d_z'45'jump_216 ::
  T_ZoneRules_158 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_z'45'jump_216 = erased
-- Once.CCC.Codegen.PushZones._.ZoneRules.z-entry
d_z'45'entry_224 ::
  T_ZoneRules_158 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_z'45'entry_224 v0
  = case coe v0 of
      C_constructor_244 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushZones._.ZoneRules.z-out-i
d_z'45'out'45'i_230 ::
  T_ZoneRules_158 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_z'45'out'45'i_230 v0
  = case coe v0 of
      C_constructor_244 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushZones._.ZoneRules.z-pro-i
d_z'45'pro'45'i_236 ::
  T_ZoneRules_158 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_ProI_74
d_z'45'pro'45'i_236 v0
  = case coe v0 of
      C_constructor_244 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushZones._.ZoneRules.z-in-i
d_z'45'in'45'i_242 ::
  T_ZoneRules_158 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_z'45'in'45'i_242 v0
  = case coe v0 of
      C_constructor_244 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushZones.clears
d_clears_246 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
d_clears_246 ~v0 v1 = du_clears_246 v1
du_clears_246 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> Bool
du_clears_246 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_922
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Codegen.PushZones._.OwedX
d_OwedX_260 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> T_Zone_18) ->
  (Integer -> Integer) ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> ()
d_OwedX_260 = erased
-- Once.CCC.Codegen.PushZones._.OwedI
d_OwedI_274 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> T_Zone_18) ->
  (Integer -> Integer) ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> ()
d_OwedI_274 = erased
-- Once.CCC.Codegen.PushZones.PushCert
d_PushCert_286 a0 a1 = ()
data T_PushCert_286
  = C_constructor_318 (Integer -> T_Zone_18) (Integer -> Integer)
                      T_ZoneRules_158 (Integer -> Bool)
                      (Integer ->
                       MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                       (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                        MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
                       MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14)
-- Once.CCC.Codegen.PushZones.PushCert.zone
d_zone_304 :: T_PushCert_286 -> Integer -> T_Zone_18
d_zone_304 v0
  = case coe v0 of
      C_constructor_318 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushZones.PushCert.cred
d_cred_306 :: T_PushCert_286 -> Integer -> Integer
d_cred_306 v0
  = case coe v0 of
      C_constructor_318 v1 v2 v3 v4 v5 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushZones.PushCert.rules
d_rules_308 :: T_PushCert_286 -> T_ZoneRules_158
d_rules_308 v0
  = case coe v0 of
      C_constructor_318 v1 v2 v3 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushZones.PushCert.owed
d_owed_310 :: T_PushCert_286 -> Integer -> Bool
d_owed_310 v0
  = case coe v0 of
      C_constructor_318 v1 v2 v3 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushZones.PushCert.o-rules
d_o'45'rules_316 ::
  T_PushCert_286 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_o'45'rules_316 v0
  = case coe v0 of
      C_constructor_318 v1 v2 v3 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushZones.CredKeep
d_CredKeep_320 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> ()
d_CredKeep_320 = erased
-- Once.CCC.Codegen.PushZones.CredTo
d_CredTo_332 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  Integer -> ()
d_CredTo_332 = erased
-- Once.CCC.Codegen.PushZones.Rules._.cred
d_cred_354 :: T_PushCert_286 -> Integer -> Integer
d_cred_354 v0 = coe d_cred_306 (coe v0)
-- Once.CCC.Codegen.PushZones.Rules._.o-rules
d_o'45'rules_356 ::
  T_PushCert_286 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_o'45'rules_356 v0 = coe d_o'45'rules_316 (coe v0)
-- Once.CCC.Codegen.PushZones.Rules._.owed
d_owed_358 :: T_PushCert_286 -> Integer -> Bool
d_owed_358 v0 = coe d_owed_310 (coe v0)
-- Once.CCC.Codegen.PushZones.Rules._.rules
d_rules_360 :: T_PushCert_286 -> T_ZoneRules_158
d_rules_360 v0 = coe d_rules_308 (coe v0)
-- Once.CCC.Codegen.PushZones.Rules._.zone
d_zone_362 :: T_PushCert_286 -> Integer -> T_Zone_18
d_zone_362 v0 = coe d_zone_304 (coe v0)
-- Once.CCC.Codegen.PushZones.Rules._.z-entry
d_z'45'entry_366 ::
  T_PushCert_286 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_z'45'entry_366 v0
  = coe d_z'45'entry_224 (coe d_rules_308 (coe v0))
-- Once.CCC.Codegen.PushZones.Rules._.z-fall
d_z'45'fall_368 ::
  T_PushCert_286 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_z'45'fall_368 = erased
-- Once.CCC.Codegen.PushZones.Rules._.z-in-i
d_z'45'in'45'i_370 ::
  T_PushCert_286 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_z'45'in'45'i_370 v0
  = coe d_z'45'in'45'i_242 (coe d_rules_308 (coe v0))
-- Once.CCC.Codegen.PushZones.Rules._.z-jump
d_z'45'jump_372 ::
  T_PushCert_286 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_z'45'jump_372 = erased
-- Once.CCC.Codegen.PushZones.Rules._.z-out-i
d_z'45'out'45'i_374 ::
  T_PushCert_286 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_z'45'out'45'i_374 v0
  = coe d_z'45'out'45'i_230 (coe d_rules_308 (coe v0))
-- Once.CCC.Codegen.PushZones.Rules._.z-pro-i
d_z'45'pro'45'i_376 ::
  T_PushCert_286 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_ProI_74
d_z'45'pro'45'i_376 v0
  = coe d_z'45'pro'45'i_236 (coe d_rules_308 (coe v0))
-- Once.CCC.Codegen.PushZones.Rules.t≢f
d_t'8802'f_380 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_PushCert_286 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> () -> AgdaAny
d_t'8802'f_380 ~v0 ~v1 ~v2 ~v3 ~v4 = du_t'8802'f_380
du_t'8802'f_380 :: AgdaAny
du_t'8802'f_380 = MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushZones.Rules.out-fall
d_out'45'fall_386 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_PushCert_286 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Integer ->
   T_ProI_74 -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out'45'fall_386 = erased
-- Once.CCC.Codegen.PushZones.Rules._.go
d_go_406 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_PushCert_286 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Integer ->
   T_ProI_74 -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_406 = erased
-- Once.CCC.Codegen.PushZones.Rules.out-jump
d_out'45'jump_422 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_PushCert_286 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out'45'jump_422 = erased
-- Once.CCC.Codegen.PushZones.Rules._.pro
d_pro_446 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_PushCert_286 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  T_ProI_74 ->
  AgdaAny -> MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_pro_446 = erased
-- Once.CCC.Codegen.PushZones.Rules._.go
d_go_450 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_PushCert_286 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_450 = erased
-- Once.CCC.Codegen.PushZones.Rules.out-entry
d_out'45'entry_464 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_PushCert_286 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out'45'entry_464 = erased
-- Once.CCC.Codegen.PushZones.Rules._.go
d_go_478 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_PushCert_286 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_478 = erased
-- Once.CCC.Codegen.PushZones.Rules.out-push
d_out'45'push_488 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_PushCert_286 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_out'45'push_488 = erased
-- Once.CCC.Codegen.PushZones.Rules._.pro
d_pro_506 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_PushCert_286 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  T_ProI_74 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_pro_506 = erased
-- Once.CCC.Codegen.PushZones.Rules._.go
d_go_522 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_PushCert_286 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_go_522 = erased
-- Once.CCC.Codegen.PushZones.Rules.out-start
d_out'45'start_536 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_PushCert_286 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out'45'start_536 = erased
-- Once.CCC.Codegen.PushZones.Rules._.pro
d_pro_552 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_PushCert_286 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  T_ProI_74 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_pro_552 = erased
-- Once.CCC.Codegen.PushZones.Rules._.f≢t
d_f'8802't_556 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_PushCert_286 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> () -> AgdaAny
d_f'8802't_556 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8
  = du_f'8802't_556
du_f'8802't_556 :: AgdaAny
du_f'8802't_556 = MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.PushZones.Rules._.go
d_go_560 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  T_PushCert_286 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_Zone_18 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_560 = erased
