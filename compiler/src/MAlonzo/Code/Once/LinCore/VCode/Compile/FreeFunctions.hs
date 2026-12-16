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

module MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VCode.Compile.FreeFunctions._.VCode
d_VCode_34 a0 a1 = ()
-- Once.LinCore.VCode.Compile.FreeFunctions._.VFun
d_VFun_36 a0 a1 = ()
-- Once.LinCore.VCode.Compile.FreeFunctions._.VIns
d_VIns_40 a0 a1 = ()
-- Once.LinCore.VCode.Compile.FreeFunctions._.VFun.blocks
d_blocks_78 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_78 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Compile.FreeFunctions._.VFun.entry
d_entry_80 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_80 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Compile.FreeFunctions._.VFun.frame
d_frame_82 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_82 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Compile.FreeFunctions._.VFun.name
d_name_84 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_84 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Compile.FreeFunctions._.VFun.params
d_params_86 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_86 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Compile.FreeFunctions._.VFun.retw
d_retw_88 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_88 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Compile.FreeFunctions.isInj₁
d_isInj'8321'_148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () -> () -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> Bool
d_isInj'8321'_148 ~v0 ~v1 ~v2 v3 = du_isInj'8321'_148 v3
du_isInj'8321'_148 ::
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> Bool
du_isInj'8321'_148 v0
  = case coe v0 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.FreeFunctions.internal?
d_internal'63'_154 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
d_internal'63'_154 ~v0 ~v1 ~v2 v3 = du_internal'63'_154 v3
du_internal'63'_154 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
du_internal'63'_154 v0
  = coe
      du_isInj'8321'_148
      (coe
         MAlonzo.Code.Once.SigOp.Info.du_sigop'45'owner_274
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v0)))
-- Once.LinCore.VCode.Compile.FreeFunctions.external-not-internal
d_external'45'not'45'internal_164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_External_250 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_external'45'not'45'internal_164 = erased
-- Once.LinCore.VCode.Compile.FreeFunctions.freeV
d_freeV_166 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_freeV_166 ~v0 v1 v2 = du_freeV_166 v1 v2
du_freeV_166 ::
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_freeV_166 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v3 v4 v5
           -> coe
                du_internal'63'_154
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v3))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v3 v4 v5
           -> coe v0 (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v3))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v3 v4 v5 v6
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v3 v4 v5
           -> coe v0 (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v3))
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.FreeFunctions.freeC
d_freeC_184 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_freeC_184 ~v0 v1 v2 = du_freeC_184 v1 v2
du_freeC_184 ::
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_freeC_184 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
             (coe du_freeV_166 (coe v0) (coe v2))
             (coe du_freeC_184 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v2 v3 v4 v5 v6
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.FreeFunctions.freeF
d_freeF_200 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_freeF_200 ~v0 v1 v2 = du_freeF_200 v1 v2
du_freeF_200 ::
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_freeF_200 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_freeC_184 (coe v0)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v1)))
      (coe
         MAlonzo.Code.Data.Bool.ListAction.du_all_18
         (coe
            (\ v2 ->
               coe
                 du_freeC_184 (coe v0)
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v1)))
-- Once.LinCore.VCode.Compile.FreeFunctions.valid
d_valid_208 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] -> Bool
d_valid_208 ~v0 v1 v2 v3 = du_valid_208 v1 v2 v3
du_valid_208 ::
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] -> Bool
du_valid_208 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Data.Bool.Base.d_not_22
         (coe
            v0 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v1))))
      (coe
         MAlonzo.Code.Data.Bool.ListAction.du_all_18
         (coe
            (\ v3 ->
               MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                 (coe
                    MAlonzo.Code.Data.Bool.Base.d_not_22
                    (coe
                       v0 (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v3))))
                 (coe du_freeF_200 (coe v0) (coe v3))))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1) (coe v2)))
-- Once.LinCore.VCode.Compile.FreeFunctions.eqStrs
d_eqStrs_218 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> Bool
d_eqStrs_218 ~v0 v1 v2 = du_eqStrs_218 v1 v2
du_eqStrs_218 ::
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] ->
  [MAlonzo.Code.Agda.Builtin.String.T_String_6] -> Bool
du_eqStrs_218 v0 v1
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
                    (coe
                       MAlonzo.Code.Agda.Builtin.String.d_primStringEquality_18 v2 v4)
                    (coe du_eqStrs_218 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.FreeFunctions.eqName
d_eqName_236 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_eqName_236 ~v0 v1 v2 = du_eqName_236 v1 v2
du_eqName_236 ::
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
du_eqName_236 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 v2
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 v3
               -> coe
                    MAlonzo.Code.Once.CCC.Label.d__'8801''7495''7473'__136 (coe v0)
                    (coe v1)
             MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 v3
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 v2
        -> case coe v2 of
             MAlonzo.Code.Once.Spec.Name.C_canonical_12 v3
               -> case coe v1 of
                    MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 v4
                      -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                    MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 v4
                      -> case coe v4 of
                           MAlonzo.Code.Once.Spec.Name.C_canonical_12 v5
                             -> coe du_eqStrs_218 (coe v3) (coe v5)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.FreeFunctions.mem
d_mem_254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_mem_254 ~v0 v1 v2 = du_mem_254 v1 v2
du_mem_254 ::
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
du_mem_254 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_any_14
      (coe du_eqName_236 (coe v1)) (coe v0)
-- Once.LinCore.VCode.Compile.FreeFunctions.step
d_step_260 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22] ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22]
d_step_260 ~v0 v1 v2 v3 = du_step_260 v1 v2 v3
du_step_260 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22] ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22]
du_step_260 v0 v1 v2
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (\ v3 ->
         MAlonzo.Code.Data.Bool.Base.d_not_22
           (coe
              du_mem_254
              (coe
                 MAlonzo.Code.Data.List.Base.du_map_22
                 (coe
                    (\ v4 ->
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v4)))
                 (coe
                    MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                    (\ v4 ->
                       MAlonzo.Code.Data.Bool.Base.d_not_22
                         (coe du_freeF_200 (coe du_mem_254 (coe v2)) (coe v4)))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0) (coe v1))))
              (coe v3)))
      v2
-- Once.LinCore.VCode.Compile.FreeFunctions.iter
d_iter_272 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22] ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22]
d_iter_272 v0 v1 v2 v3 v4
  = case coe v1 of
      0 -> coe v4
      _ -> let v5 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                d_iterNext_274 (coe v0) (coe v5) (coe v2) (coe v3) (coe v4)
                (coe du_step_260 (coe v2) (coe v3) (coe v4)))
-- Once.LinCore.VCode.Compile.FreeFunctions.iterNext
d_iterNext_274 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22] ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22] ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22]
d_iterNext_274 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         eqInt (coe MAlonzo.Code.Data.List.Base.du_length_268 v5)
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v4))
      (coe v4)
      (coe d_iter_272 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5))
-- Once.LinCore.VCode.Compile.FreeFunctions.candidateL
d_candidateL_300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Label.T_EntryId_22]
d_candidateL_300 v0 v1 v2
  = coe
      d_iter_272 (coe v0)
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v2))
      (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Data.List.Base.du_filter'7495'_674
         (\ v3 ->
            MAlonzo.Code.Data.Bool.Base.d_not_22
              (coe
                 du_eqName_236 (coe v3)
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v1))))
         (coe
            MAlonzo.Code.Data.List.Base.du_map_22
            (coe
               (\ v3 ->
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v3)))
            (coe v2)))
-- Once.LinCore.VCode.Compile.FreeFunctions.none
d_none_314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_none_314 ~v0 ~v1 = du_none_314
du_none_314 :: Bool
du_none_314 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
-- Once.LinCore.VCode.Compile.FreeFunctions.pick
d_pick_316 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Bool ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_pick_316 ~v0 v1 v2 = du_pick_316 v1 v2
du_pick_316 ::
  Bool ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
du_pick_316 v0 v1
  = if coe v0 then coe v1 else (\ v2 -> coe du_none_314)
-- Once.LinCore.VCode.Compile.FreeFunctions.freeOf
d_freeOf_322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_freeOf_322 ~v0 v1 v2 v3 = du_freeOf_322 v1 v2 v3
du_freeOf_322 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
du_freeOf_322 v0 v1 v2
  = coe
      du_pick_316 (coe du_valid_208 (coe v2) (coe v0) (coe v1)) (coe v2)
-- Once.LinCore.VCode.Compile.FreeFunctions.freeSet
d_freeSet_330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool
d_freeSet_330 v0 v1 v2
  = coe
      du_freeOf_322 (coe v1) (coe v2)
      (coe du_mem_254 (coe d_candidateL_300 (coe v0) (coe v1) (coe v2)))
-- Once.LinCore.VCode.Compile.FreeFunctions.none-all
d_none'45'all_340 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_none'45'all_340 = erased
-- Once.LinCore.VCode.Compile.FreeFunctions.picked
d_picked_354 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_picked_354 = erased
-- Once.LinCore.VCode.Compile.FreeFunctions.valid-freeSet
d_valid'45'freeSet_376 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_valid'45'freeSet_376 = erased
