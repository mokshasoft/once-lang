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

module MAlonzo.Code.Once.LinCore.VCode.Compile.LiveFunctions where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.LiveFunctions._.VCode
d_VCode_24 a0 a1 = ()
-- Once.LinCore.VCode.Compile.LiveFunctions._.VFun
d_VFun_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.LiveFunctions._.VIns
d_VIns_30 a0 a1 = ()
-- Once.LinCore.VCode.Compile.LiveFunctions._.VFun.blocks
d_blocks_66 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_66 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Compile.LiveFunctions._.VFun.entry
d_entry_68 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_68 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Compile.LiveFunctions._.VFun.frame
d_frame_70 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_70 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Compile.LiveFunctions._.VFun.name
d_name_72 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_72 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Compile.LiveFunctions._.VFun.params
d_params_74 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_74 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Compile.LiveFunctions._.VFun.retw
d_retw_76 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_76 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Compile.LiveFunctions.refsI
d_refsI_132 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22]
d_refsI_132 ~v0 v1 = du_refsI_132 v1
du_refsI_132 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22]
du_refsI_132 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v2 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v3))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v2 v3 v4
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v2))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v2 v3 v4
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v2))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.LiveFunctions.refsC
d_refsC_140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22]
d_refsC_140 ~v0 v1 = du_refsC_140 v1
du_refsC_140 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22]
du_refsC_140 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_refsI_132 (coe v1)) (coe du_refsC_140 (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LiveFunctions.refsF
d_refsF_146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22]
d_refsF_146 ~v0 v1 = du_refsF_146 v1
du_refsF_146 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22]
du_refsF_146 v0
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         du_refsC_140
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))
      (coe
         MAlonzo.Code.Data.List.Base.du_concatMap_246
         (coe
            (\ v1 ->
               coe
                 du_refsC_140
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)))
-- Once.LinCore.VCode.Compile.LiveFunctions.eqNats
d_eqNats_152 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_eqNats_152 ~v0 v1 v2 = du_eqNats_152 v1 v2
du_eqNats_152 :: [Integer] -> [Integer] -> Bool
du_eqNats_152 v0 v1
  = case coe v0 of
      []
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             (:) v2 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      (:) v2 v3
        -> case coe v1 of
             [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe eqInt (coe v2) (coe v4)) (coe du_eqNats_152 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LiveFunctions.eqCanon
d_eqCanon_162 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Bool
d_eqCanon_162 ~v0 v1 v2 = du_eqCanon_162 v1 v2
du_eqCanon_162 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Bool
du_eqCanon_162 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Name.C_canonical_12 v2
        -> case coe v1 of
             MAlonzo.Code.Once.Spec.Name.C_canonical_12 v3
               -> coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_eqStrs_218
                    (coe v2) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LiveFunctions.eqRef
d_eqRef_168 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_eqRef_168 ~v0 v1 v2 = du_eqRef_168 v1 v2
du_eqRef_168 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
du_eqRef_168 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 v2
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 v3
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                    (coe
                       eqInt (coe MAlonzo.Code.Once.CCC.Label.d_idx_18 (coe v2))
                       (coe MAlonzo.Code.Once.CCC.Label.d_idx_18 (coe v3)))
                    (coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          du_eqNats_152 (coe MAlonzo.Code.Once.CCC.Label.d_path_16 (coe v2))
                          (coe MAlonzo.Code.Once.CCC.Label.d_path_16 (coe v3)))
                       (coe
                          du_eqCanon_162
                          (coe MAlonzo.Code.Once.CCC.Label.d_owner_14 (coe v2))
                          (coe MAlonzo.Code.Once.CCC.Label.d_owner_14 (coe v3))))
             MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 v3
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 v2
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 v3
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 v3
               -> coe du_eqCanon_162 (coe v2) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LiveFunctions.Mark
d_Mark_178 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Mark_178 = erased
-- Once.LinCore.VCode.Compile.LiveFunctions.hit
d_hit_180 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
d_hit_180 ~v0 v1 v2 = du_hit_180 v1 v2
du_hit_180 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Bool
du_hit_180 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe v2))
             (coe
                du_eqRef_168 (coe v0)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.LiveFunctions.visit
d_visit_188 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_visit_188 ~v0 v1 v2 v3 = du_visit_188 v1 v2 v3
du_visit_188 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_visit_188 v0 v1 v2
  = case coe v0 of
      0 -> coe v2
      _ -> let v3 = subInt (coe v0) (coe (1 :: Integer)) in
           coe
             (case coe v1 of
                [] -> coe v2
                (:) v4 v5
                  -> coe
                       du_visit_188 (coe v3)
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32
                          (coe
                             MAlonzo.Code.Data.List.Base.du_concatMap_246
                             (coe
                                (\ v6 ->
                                   coe
                                     du_refsF_146
                                     (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v6))))
                             (coe
                                MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                                (coe du_hit_180 (coe v4)) v2))
                          (coe v5))
                       (coe
                          MAlonzo.Code.Data.List.Base.du_map_22
                          (coe
                             (\ v6 ->
                                coe
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                  (coe
                                     MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                                     (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v6))
                                     (coe du_hit_180 (coe v4) (coe v6)))
                                  (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v6))))
                          (coe v2))
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Compile.LiveFunctions.marks
d_marks_210 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_marks_210 ~v0 v1 v2 = du_marks_210 v1 v2
du_marks_210 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_marks_210 v0 v1
  = coe
      du_visit_188
      (coe
         addInt (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (coe
               MAlonzo.Code.Data.List.Base.du_concatMap_246 (coe du_refsF_146)
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v1)))))
      (coe du_refsF_146 (coe v0))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v2 ->
               coe
                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8) (coe v2)))
         (coe v1))
-- Once.LinCore.VCode.Compile.LiveFunctions.kept
d_kept_218 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_kept_218 ~v0 v1 = du_kept_218 v1
du_kept_218 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_kept_218 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe (\ v1 -> MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du_filter'7495'_674
         (\ v1 -> MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1)) v0)
-- Once.LinCore.VCode.Compile.LiveFunctions.dropped
d_dropped_220 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_dropped_220 ~v0 v1 = du_dropped_220 v1
du_dropped_220 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_dropped_220 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe (\ v1 -> MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))
      (coe
         MAlonzo.Code.Data.List.Base.du_filter'7495'_674
         (\ v1 ->
            MAlonzo.Code.Data.Bool.Base.d_not_22
              (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1)))
         v0)
-- Once.LinCore.VCode.Compile.LiveFunctions.closed
d_closed_228 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] -> Bool
d_closed_228 ~v0 v1 v2 = du_closed_228 v1 v2
du_closed_228 ::
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] -> Bool
du_closed_228 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d_not_22
      (coe
         MAlonzo.Code.Data.Bool.ListAction.du_any_14
         (coe
            (\ v2 ->
               coe
                 MAlonzo.Code.Data.Bool.ListAction.du_any_14
                 (coe
                    du_eqRef_168
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v2)))
                 (coe v0)))
         (coe v1))
-- Once.LinCore.VCode.Compile.LiveFunctions.checked
d_checked_236 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_checked_236 ~v0 v1 v2 v3 = du_checked_236 v1 v2 v3
du_checked_236 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_checked_236 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         du_closed_228
         (coe
            MAlonzo.Code.Data.List.Base.du_concatMap_246 (coe du_refsF_146)
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0)
               (coe du_kept_218 (coe v2))))
         (coe du_dropped_220 (coe v2)))
      (coe du_kept_218 (coe v2)) (coe v1)
-- Once.LinCore.VCode.Compile.LiveFunctions.liveFns
d_liveFns_244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
d_liveFns_244 ~v0 v1 v2 = du_liveFns_244 v1 v2
du_liveFns_244 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228]
du_liveFns_244 v0 v1
  = coe
      du_checked_236 (coe v0) (coe v1)
      (coe du_marks_210 (coe v0) (coe v1))
