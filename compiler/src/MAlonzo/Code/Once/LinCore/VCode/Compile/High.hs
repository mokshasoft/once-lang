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

module MAlonzo.Code.Once.LinCore.VCode.Compile.High where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Bounds
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Emit
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.High._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.High._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.High._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.High._.VFun.arms
d_arms_274 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_arms_274 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_arms_258 (coe v0)
-- Once.LinCore.VCode.Compile.High._.VFun.blocks
d_blocks_276 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_276 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)
-- Once.LinCore.VCode.Compile.High._.VFun.entry
d_entry_278 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_278 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)
-- Once.LinCore.VCode.Compile.High._.VFun.frame
d_frame_280 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_280 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0)
-- Once.LinCore.VCode.Compile.High._.VFun.name
d_name_282 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_282 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0)
-- Once.LinCore.VCode.Compile.High._.VFun.params
d_params_284 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_284 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)
-- Once.LinCore.VCode.Compile.High._.VFun.retw
d_retw_286 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_286 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0)
-- Once.LinCore.VCode.Compile.High.calleesK
d_calleesK_352 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6]
d_calleesK_352 ~v0 v1 = du_calleesK_352 v1
du_calleesK_352 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6]
du_calleesK_352 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v2 v3
           -> let v4 = coe du_calleesK_352 (coe v3) in
              coe
                (case coe v2 of
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v5 v6 v7
                     -> coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5)
                          (coe du_calleesK_352 (coe v3))
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v5 v6 v7
                     -> coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5)
                          (coe du_calleesK_352 (coe v3))
                   _ -> coe v4)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.High.bodies
d_bodies_376 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
d_bodies_376 ~v0 v1 = du_bodies_376 v1
du_bodies_376 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188]
du_bodies_376 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v1 ->
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1)))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)))
-- Once.LinCore.VCode.Compile.High.callees
d_callees_380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6]
d_callees_380 ~v0 v1 = du_callees_380 v1
du_callees_380 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6]
du_callees_380 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246 (coe du_calleesK_352)
      (coe du_bodies_376 (coe v0))
-- Once.LinCore.VCode.Compile.High.funAt
d_funAt_384 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_funAt_384 ~v0 v1 v2 = du_funAt_384 v1 v2
du_funAt_384 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_funAt_384 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_eqName_238
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
             (coe du_funAt_384 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.High.Found
d_Found_394 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Found_394 = erased
-- Once.LinCore.VCode.Compile.High.boundOf
d_boundOf_396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Maybe Integer
d_boundOf_396 ~v0 v1 v2 = du_boundOf_396 v1 v2
du_boundOf_396 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Maybe Integer
du_boundOf_396 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.FreeFunctions.du_eqName_238
                       (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v4))
                       (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v1)))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                    (coe du_boundOf_396 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.High.Search.look
d_look_418 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer
d_look_418 ~v0 ~v1 v2 ~v3 v4 v5 = du_look_418 v2 v4 v5
du_look_418 ::
  Integer ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer
du_look_418 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 (\ v3 -> v3) v0
      (coe du_boundOf_396 (coe v1) (coe v2))
-- Once.LinCore.VCode.Compile.High.Search.Top.maxL
d_maxL_444 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [Integer] -> Integer
d_maxL_444 ~v0 ~v1 ~v2 ~v3 ~v4 = du_maxL_444
du_maxL_444 :: [Integer] -> Integer
du_maxL_444
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe MAlonzo.Code.Data.Nat.Base.d__'8852'__208)
      (coe (0 :: Integer))
-- Once.LinCore.VCode.Compile.High.Search.Top.top
d_top_446 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_top_446 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_regFramed_3068
         (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
      (coe v2)
      (coe
         du_at_454 (coe v2) (coe v3) (coe v4) (coe v5)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_allocOf_3072
            (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_usesF_946
            (coe v5)))
-- Once.LinCore.VCode.Compile.High.Search.Top._.at
d_at_454 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [Integer] -> Integer
d_at_454 ~v0 ~v1 v2 v3 v4 v5 v6 v7 = du_at_454 v2 v3 v4 v5 v6 v7
du_at_454 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [Integer] -> Integer
du_at_454 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
        -> coe
             MAlonzo.Code.Data.Nat.Base.d__'8851'__236 (coe v0)
             (coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                      (coe
                         addInt
                         (coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_argBase_1128)
                         (coe
                            MAlonzo.Code.Data.List.Base.du_length_268
                            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v3))))
                      (coe
                         du_regs_466 (coe v0) (coe v6)
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v3))))
                   (coe
                      du_maxL_444
                      (coe
                         MAlonzo.Code.Data.List.Base.du_map_22
                         (coe
                            du_code_488 (coe v0) (coe v1) (coe v2) (coe v6) (coe v5)
                            (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18))
                         (coe du_bodies_376 (coe v3)))))
                (coe
                   du_maxL_444
                   (coe
                      MAlonzo.Code.Data.List.Base.du_map_22
                      (coe
                         (\ v8 ->
                            coe
                              du_regs_466 (coe v0) (coe v6)
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v8))))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v3)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.High.Search.Top._._.regs
d_regs_466 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer -> [Integer] -> [Integer] -> Integer
d_regs_466 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 v9
  = du_regs_466 v2 v6 v9
du_regs_466 ::
  Integer -> (Integer -> Integer) -> [Integer] -> Integer
du_regs_466 v0 v1 v2
  = coe
      du_maxL_444
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v3 ->
               coe
                 MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                 (coe ltInt (coe v1 v3) (coe v0))
                 (coe addInt (coe (1 :: Integer)) (coe v1 v3))
                 (coe (0 :: Integer))))
         (coe v2))
-- Once.LinCore.VCode.Compile.High.Search.Top._._.conv
d_conv_472 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Integer
d_conv_472 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 = du_conv_472 v9
du_conv_472 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Integer
du_conv_472 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v2 v3 v4
           -> coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe
                   addInt
                   (coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_argBase_1128)
                   (coe MAlonzo.Code.Data.List.Base.du_length_268 v3))
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v4)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v2 v3 v4
           -> coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe
                   addInt
                   (coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_argBase_1128)
                   (coe MAlonzo.Code.Data.List.Base.du_length_268 v3))
                (coe MAlonzo.Code.Data.List.Base.du_length_268 v4)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.High.Search.Top._._.code
d_code_488 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (Integer -> Integer) ->
  Integer ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_code_488 ~v0 ~v1 v2 v3 v4 ~v5 v6 ~v7 v8 v9 v10
  = du_code_488 v2 v3 v4 v6 v8 v9 v10
du_code_488 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (Integer -> Integer) ->
  [Integer] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_code_488 v0 v1 v2 v3 v4 v5 v6
  = let v7 = 0 :: Integer in
    coe
      (case coe v6 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v8 v9
           -> coe
                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                      (coe
                         du_regs_466 (coe v0) (coe v3)
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_368
                            (coe v8)))
                      (coe du_conv_472 (coe v8)))
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_writesAt_2954
                      (coe v0) (coe v1) (coe v2)
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_quiet_2548 (coe v1)
                         (coe v4) (coe (\ v10 -> ltInt (coe v3 v10) (coe v0))))
                      (coe v5) (coe v6)))
                (coe
                   du_code_488 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v8)) (coe v9))
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v8
           -> coe MAlonzo.Code.Data.List.Base.du_length_268 v8
         _ -> coe v7)
-- Once.LinCore.VCode.Compile.High.Search.visit
d_visit_510 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_visit_510 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      d_new_514 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe du_boundOf_396 (coe v7) (coe v6))
      (coe du_funAt_384 (coe v5) (coe v6)) (coe v7)
-- Once.LinCore.VCode.Compile.High.Search.visits
d_visits_512 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_visits_512 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v6 of
      [] -> coe v7
      (:) v8 v9
        -> coe
             d_visits_512 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
             (coe v9)
             (coe
                d_visit_510 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                (coe v8) (coe v7))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.High.Search.new
d_new_514 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Maybe Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_new_514 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10 -> coe v9
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> case coe v8 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
               -> case coe v4 of
                    0 -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6) (coe v2))
                           (coe v9)
                    _ -> let v11 = subInt (coe v4) (coe (1 :: Integer)) in
                         coe
                           (coe
                              d_close_516 (coe v0) (coe v1) (coe v2) (coe v3) (coe v6) (coe v10)
                              (coe
                                 d_visits_512 (coe v0) (coe v1) (coe v2) (coe v3) (coe v11) (coe v5)
                                 (coe du_callees_380 (coe v10))
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6)
                                       (coe v2))
                                    (coe v9))))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6) (coe v2))
                    (coe v9)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.High.Search.close
d_close_516 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_close_516 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
         (coe
            d_top_446 (coe v0) (coe v1) (coe v2) (coe v3)
            (coe du_look_418 (coe v2) (coe v6)) (coe v5)))
      (coe v6)
-- Once.LinCore.VCode.Compile.High.Search.found
d_found_586 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_found_586 v0 v1 v2 v3 v4 v5
  = coe
      d_visits_512 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v5))
      (coe v5)
      (coe
         MAlonzo.Code.Data.List.Base.du_concatMap_246 (coe du_callees_380)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4) (coe v5)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Compile.High.Search.heldP
d_heldP_592 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
d_heldP_592 ~v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_heldP_592 v2 v3 v4 v5 v6 v7
du_heldP_592 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] -> Bool
du_heldP_592 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Data.Bool.ListAction.du_all_18
         (coe
            (\ v6 ->
               MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
                 (coe
                    MAlonzo.Code.Data.Nat.Base.d__'8851'__236
                    (coe
                       addInt
                       (coe MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_argBase_1128)
                       (coe
                          MAlonzo.Code.Data.List.Base.du_length_268
                          (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v6))))
                    (coe v0))
                 (coe
                    MAlonzo.Code.Once.LinCore.VCode.Compile.Bounds.d_boundE_152
                    (coe v2) (coe v0)
                    (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v6)))))
         (coe v4))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Bounds.d_heldT_248 (coe v2)
         (coe v0)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_sig'45'clob_984 (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Bounds.d_boundE_152
            (coe v2) (coe v0)
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v3)))
         (coe v5))
-- Once.LinCore.VCode.Compile.High.Search.Emitted.progAt
d_progAt_622 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
d_progAt_622 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_progR_3208 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v7) (coe v4) (coe v5) (coe v6)
-- Once.LinCore.VCode.Compile.High.Search.Emitted.all-k
d_all'45'k_626 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer
d_all'45'k_626 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 = du_all'45'k_626 v2
du_all'45'k_626 :: Integer -> Integer
du_all'45'k_626 v0 = coe v0
-- Once.LinCore.VCode.Compile.High.Search.Emitted.pick
d_pick_628 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
d_pick_628 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v7) (coe v8)
      (coe
         d_progAt_622 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe (\ v9 -> v2)))
-- Once.LinCore.VCode.Compile.High.Search.Emitted.emitAt
d_emitAt_634 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
d_emitAt_634 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      d_pick_628 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6)
      (coe
         du_heldP_592 (coe v2) (coe v3) (coe v7) (coe v5) (coe v6) (coe v8))
      (coe v8)
-- Once.LinCore.VCode.Compile.High.Search.Emitted.emitted
d_emitted_640 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
d_emitted_640 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      d_emitAt_634 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe du_look_418 (coe v2) (coe v7))
      (coe
         d_progAt_622 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe du_look_418 (coe v2) (coe v7)))
-- Once.LinCore.VCode.Compile.High.Search.progH
d_progH_644 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
d_progH_644 v0 v1 v2 v3 v4 v5 v6
  = coe
      d_emitted_640 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6)
      (coe
         d_found_586 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5) (coe v6))
