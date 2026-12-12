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

module MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.Alloc._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Alloc._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Alloc._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Alloc._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Alloc._.VBlock.body
d_body_208 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_body_208 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VBlock.params
d_params_210 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 -> [AgdaAny]
d_params_210 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.blocks
d_blocks_226 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152]
d_blocks_226 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.entry
d_entry_228 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_entry_228 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.frame
d_frame_230 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> Integer
d_frame_230 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_186 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.name
d_name_232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_184 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.params
d_params_234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> [AgdaAny]
d_params_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_188 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.retw
d_retw_236 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> Integer
d_retw_236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_194 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc.memN
d_memN_268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Bool
d_memN_268 ~v0 v1 = du_memN_268 v1
du_memN_268 :: Integer -> [Integer] -> Bool
du_memN_268 v0
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_any_14 (coe eqInt (coe v0))
-- Once.LinCore.VCode.Compile.Alloc.unionN
d_unionN_274 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_unionN_274 ~v0 v1 v2 = du_unionN_274 v1 v2
du_unionN_274 :: [Integer] -> [Integer] -> [Integer]
du_unionN_274 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v2 v3 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe du_memN_268 v2 v3) (coe v3)
              (coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v3))))
      (coe v1) (coe v0)
-- Once.LinCore.VCode.Compile.Alloc.minusN
d_minusN_284 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_minusN_284 ~v0 v1 v2 = du_minusN_284 v1 v2
du_minusN_284 :: [Integer] -> [Integer] -> [Integer]
du_minusN_284 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (\ v2 ->
         MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_268 v2 v1))
      v0
-- Once.LinCore.VCode.Compile.Alloc.useI
d_useI_292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_useI_292 ~v0 v1 = du_useI_292 v1
du_useI_292 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_useI_292 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v1 v2 v3 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_106 v1 v2 v3
        -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_116 v1 v2 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_124 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.defI
d_defI_294 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_defI_294 ~v0 v1 = du_defI_294 v1
du_defI_294 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_defI_294 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vst_50 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_valloc_64 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfree_70 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v1 v2 v3 -> coe v3
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_106 v1 v2 v3
        -> coe v3
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_116 v1 v2 v3 v4
        -> coe v4
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_124 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.copyOf
d_copyOf_440 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_copyOf_440 ~v0 v1 = du_copyOf_440 v1
du_copyOf_440 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_copyOf_440 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Alloc.Edges
d_Edges_448 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Edges_448 = erased
-- Once.LinCore.VCode.Compile.Alloc.pairs
d_pairs_450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairs_450 ~v0 v1 v2 = du_pairs_450 v1 v2
du_pairs_450 ::
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairs_450 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Data.List.Base.du_concatMap_246
              (coe
                 (\ v3 ->
                    coe
                      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                      (coe eqInt (coe v2) (coe v3))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                      (coe
                         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3))
                         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
              (coe v1)))
      (coe v0)
-- Once.LinCore.VCode.Compile.Alloc.Walk.jlive
d_jlive_466 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
d_jlive_466 ~v0 v1 v2 v3 v4 = du_jlive_466 v1 v2 v3 v4
du_jlive_466 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
du_jlive_466 v0 v1 v2 v3
  = coe
      du_unionN_274 (coe v3) (coe du_minusN_284 (coe v0 v2) (coe v1 v2))
-- Once.LinCore.VCode.Compile.Alloc.Walk.atCall
d_atCall_472 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [Integer] -> [Integer]
d_atCall_472 ~v0 ~v1 ~v2 v3 v4 = du_atCall_472 v3 v4
du_atCall_472 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [Integer] -> [Integer]
du_atCall_472 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_106 v3 v4 v5
           -> coe du_minusN_284 (coe v1) (coe v5)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_116 v3 v4 v5 v6
           -> coe du_minusN_284 (coe v1) (coe v6)
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Alloc.Walk.walkI
d_walkI_496 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walkI_496 ~v0 ~v1 ~v2 v3 v4 = du_walkI_496 v3 v4
du_walkI_496 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walkI_496 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       du_unionN_274 (coe du_useI_292 (coe v0))
                       (coe du_minusN_284 (coe v2) (coe du_defI_294 (coe v0))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Data.List.Base.du__'43''43'__32
                          (coe
                             du_pairs_450 (coe du_defI_294 (coe v0))
                             (coe du_minusN_284 (coe v2) (coe du_copyOf_440 (coe v0))))
                          (coe
                             MAlonzo.Code.Data.List.Base.du__'43''43'__32
                             (coe
                                du_pairs_450 (coe du_defI_294 (coe v0)) (coe du_defI_294 (coe v0)))
                             (coe v4)))
                       (coe du_unionN_274 (coe du_atCall_472 (coe v0) (coe v2)) (coe v5)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Walk.walk3
d_walk3_506 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walk3_506 ~v0 v1 v2 v3 = du_walk3_506 v1 v2 v3
du_walk3_506 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walk3_506 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v3 v4
        -> coe
             du_walkI_496 (coe v3) (coe du_walk3_506 (coe v0) (coe v1) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_jlive_466 (coe v0) (coe v1) (coe v3) (coe v4))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v3 v4 v5 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_unionN_274
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe
                   du_unionN_274
                   (coe du_jlive_466 (coe v0) (coe v1) (coe v4) (coe v5))
                   (coe du_jlive_466 (coe v0) (coe v1) (coe v6) (coe v7))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Walk.walk
d_walk_528 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walk_528 ~v0 v1 v2 v3 = du_walk_528 v1 v2 v3
du_walk_528 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walk_528 v0 v1 v2
  = coe du_liveOf_536 (coe du_walk3_506 (coe v0) (coe v1) (coe v2))
-- Once.LinCore.VCode.Compile.Alloc.Walk._.liveOf
d_liveOf_536 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_liveOf_536 ~v0 ~v1 ~v2 ~v3 v4 = du_liveOf_536 v4
du_liveOf_536 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_liveOf_536 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Walk.cross
d_cross_542 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> [Integer]
d_cross_542 ~v0 v1 v2 v3 = du_cross_542 v1 v2 v3
du_cross_542 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> [Integer]
du_cross_542 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe du_walk3_506 (coe v0) (coe v1) (coe v2)))
-- Once.LinCore.VCode.Compile.Alloc.blockAt
d_blockAt_546 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152
d_blockAt_546 ~v0 v1 v2 = du_blockAt_546 v1 v2
du_blockAt_546 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152
du_blockAt_546 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_blockAt_546 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.lookupL
d_lookupL_560 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [[Integer]] -> Integer -> [Integer]
d_lookupL_560 ~v0 v1 v2 = du_lookupL_560 v1 v2
du_lookupL_560 :: [[Integer]] -> Integer -> [Integer]
du_lookupL_560 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             0 -> coe v2
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_lookupL_560 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.paramsOf
d_paramsOf_574 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  Integer -> [Integer]
d_paramsOf_574 ~v0 v1 v2 = du_paramsOf_574 v1 v2
du_paramsOf_574 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  Integer -> [Integer]
du_paramsOf_574 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 ->
         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v2))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe du_blockAt_546 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.Alloc.eqN
d_eqN_580 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_eqN_580 ~v0 v1 v2 = du_eqN_580 v1 v2
du_eqN_580 :: [Integer] -> [Integer] -> Bool
du_eqN_580 v0 v1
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
                    (coe eqInt (coe v2) (coe v4)) (coe du_eqN_580 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.eqL
d_eqL_590 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [[Integer]] -> [[Integer]] -> Bool
d_eqL_590 ~v0 v1 v2 = du_eqL_590 v1 v2
du_eqL_590 :: [[Integer]] -> [[Integer]] -> Bool
du_eqL_590 v0 v1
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
                    (coe du_eqN_580 (coe v2) (coe v4))
                    (coe du_eqL_590 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.liveIns
d_liveIns_600 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  Integer -> [[Integer]] -> [[Integer]]
d_liveIns_600 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe v3
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                du_nextOr_616 (coe v0) (coe v1) (coe v4) (coe v3)
                (coe
                   MAlonzo.Code.Data.List.Base.du_map_22
                   (coe
                      (\ v5 ->
                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                           (coe
                              du_walk_528 (coe du_lookupL_560 (coe v3))
                              (coe du_paramsOf_574 (coe v1))
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v5)))))
                   (coe v1)))
-- Once.LinCore.VCode.Compile.Alloc._.nextOr
d_nextOr_616 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  Integer ->
  [[Integer]] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  Integer -> [[Integer]] -> [[Integer]] -> [[Integer]]
d_nextOr_616 v0 ~v1 ~v2 ~v3 v4 v5 v6 v7
  = du_nextOr_616 v0 v4 v5 v6 v7
du_nextOr_616 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  Integer -> [[Integer]] -> [[Integer]] -> [[Integer]]
du_nextOr_616 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_eqL_590 (coe v3) (coe v4)) (coe v4)
      (coe d_liveIns_600 (coe v0) (coe v1) (coe v2) (coe v4))
-- Once.LinCore.VCode.Compile.Alloc.copyPair
d_copyPair_628 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_copyPair_628 ~v0 v1 = du_copyPair_628 v1
du_copyPair_628 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_copyPair_628 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Alloc.zipP
d_zipP_636 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_zipP_636 ~v0 v1 v2 = du_zipP_636 v1 v2
du_zipP_636 ::
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_zipP_636 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             [] -> coe v1
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v4))
                    (coe du_zipP_636 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.movesC
d_movesC_652 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_movesC_652 ~v0 v1 v2 = du_movesC_652 v1 v2
du_movesC_652 ::
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_movesC_652 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_copyPair_628 (coe v2))
             (coe du_movesC_652 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v2 v3
        -> coe du_zipP_636 (coe v3) (coe v0 v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_zipP_636 (coe v4) (coe v0 v3))
             (coe du_zipP_636 (coe v6) (coe v0 v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.namesC
d_namesC_684 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> [Integer]
d_namesC_684 ~v0 v1 = du_namesC_684 v1
du_namesC_684 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 -> [Integer]
du_namesC_684 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v1 v2
        -> coe
             du_unionN_274 (coe du_useI_292 (coe v1))
             (coe
                du_unionN_274 (coe du_defI_294 (coe v1))
                (coe du_namesC_684 (coe v2)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v1 v2 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v1 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph
d_Graph_706 a0 = ()
data T_Graph_706
  = C_graph_724 [Integer] [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
                [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] [Integer]
-- Once.LinCore.VCode.Compile.Alloc.Graph.names
d_names_716 :: T_Graph_706 -> [Integer]
d_names_716 v0
  = case coe v0 of
      C_graph_724 v1 v2 v3 v4 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph.confl
d_confl_718 ::
  T_Graph_706 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_confl_718 v0
  = case coe v0 of
      C_graph_724 v1 v2 v3 v4 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph.moves
d_moves_720 ::
  T_Graph_706 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_moves_720 v0
  = case coe v0 of
      C_graph_724 v1 v2 v3 v4 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph.cross
d_cross_722 :: T_Graph_706 -> [Integer]
d_cross_722 v0
  = case coe v0 of
      C_graph_724 v1 v2 v3 v4 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.blkG
d_blkG_726 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blkG_726 ~v0 v1 v2 v3 v4 = du_blkG_726 v1 v2 v3 v4
du_blkG_726 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_blkG_726 v0 v1 v2 v3
  = case coe v3 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v3))
      (:) v4 v5
        -> coe
             du_blkStep_748 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe
                du_walk_528 (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v4)))
             (coe
                du_blkG_726 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc._.blkStep
d_blkStep_748 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blkStep_748 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10 v11
  = du_blkStep_748 v6 v7 v8 v9 v10 v11
du_blkStep_748 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_blkStep_748 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
               -> case coe v9 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 du_pairs_450
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v3))
                                 (coe v0 v2))
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_pairs_450
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v3))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160
                                       (coe v3)))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v7)
                                    (coe v8))))
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_movesC_652 (coe v1)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v3)))
                                 (coe v10))
                              (coe
                                 du_unionN_274
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v3))
                                 (coe
                                    du_unionN_274
                                    (coe
                                       du_namesC_684
                                       (coe
                                          MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162
                                          (coe v3)))
                                    (coe v11))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.livesF
d_livesF_766 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> [[Integer]]
d_livesF_766 v0 v1
  = coe
      d_liveIns_600 (coe v0)
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v1))
      (coe
         addInt
         (coe
            addInt (coe (2 :: Integer))
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v1))))
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v1))))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe (\ v2 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v1)))
-- Once.LinCore.VCode.Compile.Alloc.graphOf
d_graphOf_774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> T_Graph_706
d_graphOf_774 v0 v1
  = coe du_graphL_812 (coe v1) (coe d_livesF_766 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.Alloc._.graphW
d_graphW_782 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Graph_706
d_graphW_782 ~v0 ~v1 v2 v3 v4 v5 v6 = du_graphW_782 v2 v3 v4 v5 v6
du_graphW_782 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Graph_706
du_graphW_782 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> case coe v8 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
                      -> coe
                           C_graph_724
                           (coe
                              du_unionN_274
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_188 (coe v0))
                              (coe
                                 du_unionN_274
                                 (coe
                                    du_namesC_684
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190 (coe v0)))
                                 (coe v10)))
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 du_pairs_450
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_188 (coe v0))
                                 (coe v5))
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_pairs_450
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_188 (coe v0))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_188
                                       (coe v0)))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v6)
                                    (coe v7))))
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 du_movesC_652 (coe v2)
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190 (coe v0)))
                              (coe v9))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_foldr_216
                              (coe
                                 (\ v11 ->
                                    coe
                                      du_unionN_274
                                      (coe
                                         du_cross_542 (coe v1) (coe v2)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162
                                            (coe v11)))))
                              (coe
                                 du_cross_542 (coe v1) (coe v2)
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190 (coe v0)))
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc._.graphP
d_graphP_804 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  (Integer -> [Integer]) -> (Integer -> [Integer]) -> T_Graph_706
d_graphP_804 ~v0 ~v1 v2 v3 v4 = du_graphP_804 v2 v3 v4
du_graphP_804 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  (Integer -> [Integer]) -> (Integer -> [Integer]) -> T_Graph_706
du_graphP_804 v0 v1 v2
  = coe
      du_graphW_782 (coe v0) (coe v1) (coe v2)
      (coe
         du_walk_528 (coe v1) (coe v2)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190 (coe v0)))
      (coe
         du_blkG_726 (coe v1) (coe v2) (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0)))
-- Once.LinCore.VCode.Compile.Alloc._.graphL
d_graphL_812 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  [[Integer]] -> T_Graph_706
d_graphL_812 ~v0 ~v1 v2 v3 = du_graphL_812 v2 v3
du_graphL_812 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  [[Integer]] -> T_Graph_706
du_graphL_812 v0 v1
  = coe
      du_graphP_804 (coe v0) (coe du_lookupL_560 (coe v1))
      (coe
         du_paramsOf_574
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0)))
-- Once.LinCore.VCode.Compile.Alloc.Col
d_Col_818 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Col_818 = erased
-- Once.LinCore.VCode.Compile.Alloc.colOf
d_colOf_820 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe Integer
d_colOf_820 ~v0 v1 v2 = du_colOf_820 v1 v2
du_colOf_820 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe Integer
du_colOf_820 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v4) (coe v1))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                    (coe du_colOf_820 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.ends
d_ends_832 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
d_ends_832 ~v0 v1 v2 = du_ends_832 v1 v2
du_ends_832 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
du_ends_832 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe
         (\ v2 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe
                 eqInt (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                 (coe v1))
              (coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
              (coe
                 MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                 (coe
                    eqInt (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))
                    (coe v1))
                 (coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v2))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      (coe v0)
-- Once.LinCore.VCode.Compile.Alloc.colours
d_colours_840 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [Integer] -> [Integer]
d_colours_840 ~v0 v1 v2 = du_colours_840 v1 v2
du_colours_840 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [Integer] -> [Integer]
du_colours_840 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v4 ->
                coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                  (coe du_colours_840 (coe v0) (coe v3)))
             (coe du_colours_840 (coe v0) (coe v3))
             (coe du_colOf_820 (coe v0) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.leastFree
d_leastFree_852 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_leastFree_852 ~v0 v1 = du_leastFree_852 v1
du_leastFree_852 :: [Integer] -> Integer
du_leastFree_852 v0
  = coe
      du_go_860 (coe v0) (coe (0 :: Integer))
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v0))
-- Once.LinCore.VCode.Compile.Alloc._.go
d_go_860 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Integer -> Integer
d_go_860 ~v0 v1 v2 v3 = du_go_860 v1 v2 v3
du_go_860 :: [Integer] -> Integer -> Integer -> Integer
du_go_860 v0 v1 v2
  = case coe v2 of
      0 -> coe v1
      _ -> let v3 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_memN_268 v1 v0)
                (coe
                   du_go_860 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                   (coe v3))
                (coe v1))
-- Once.LinCore.VCode.Compile.Alloc.pick
d_pick_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Integer
d_pick_868 ~v0 v1 v2 = du_pick_868 v1 v2
du_pick_868 :: [Integer] -> [Integer] -> Integer
du_pick_868 v0 v1
  = case coe v1 of
      [] -> coe du_leastFree_852 (coe v0)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_memN_268 v2 v0) (coe du_pick_868 (coe v0) (coe v3))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.colourAll
d_colourAll_878 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  T_Graph_706 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_colourAll_878 ~v0 v1 v2 v3 v4 = du_colourAll_878 v1 v2 v3 v4
du_colourAll_878 ::
  Integer ->
  T_Graph_706 ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_colourAll_878 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             du_colourAll_878 (coe v0) (coe v1) (coe v5)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                   (coe
                      du_pick_868
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                         (coe
                            du_colours_840 (coe v3)
                            (coe du_ends_832 (coe d_confl_718 (coe v1)) (coe v4)))
                         (coe
                            MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                            (coe du_memN_268 v4 (d_cross_722 (coe v1)))
                            (coe MAlonzo.Code.Data.List.Base.d_upTo_402 v0)
                            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                      (coe
                         du_colours_840 (coe v3)
                         (coe du_ends_832 (coe d_moves_720 (coe v1)) (coe v4)))))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.backE
d_backE_900 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_backE_900 ~v0 v1 v2 v3 v4 = du_backE_900 v1 v2 v3 v4
du_backE_900 ::
  (Integer -> [Integer]) ->
  Integer ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_backE_900 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14 (coe v2) (coe v1))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0 v2) (coe v3))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.LinCore.VCode.Compile.Alloc.cat2
d_cat2_910 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cat2_910 ~v0 v1 v2 = du_cat2_910 v1 v2
du_cat2_910 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cat2_910 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v2) (coe v4))
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.backC
d_backC_920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_backC_920 ~v0 v1 v2 v3 = du_backC_920 v1 v2 v3
du_backC_920 ::
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_backC_920 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v3 v4
        -> coe du_backC_920 (coe v0) (coe v1) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v3 v4
        -> coe du_backE_900 (coe v0) (coe v1) (coe v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v3 v4 v5 v6 v7
        -> coe
             du_cat2_910 (coe du_backE_900 (coe v0) (coe v1) (coe v4) (coe v5))
             (coe du_backE_900 (coe v0) (coe v1) (coe v6) (coe v7))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.backF
d_backF_962 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_backF_962 ~v0 v1 v2 v3 = du_backF_962 v1 v2 v3
du_backF_962 ::
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_backF_962 v0 v1 v2
  = case coe v2 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v2)
      (:) v3 v4
        -> coe
             du_cat2_910
             (coe
                du_backC_920 (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v3)))
             (coe
                du_backF_962 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.backFirst
d_backFirst_976 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [Integer] -> [Integer]
d_backFirst_976 ~v0 v1 v2 = du_backFirst_976 v1 v2
du_backFirst_976 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [Integer] -> [Integer]
du_backFirst_976 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                (\ v4 -> coe du_memN_268 v4 v2) v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                   (\ v4 ->
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_268 v4 v2))
                        (coe du_memN_268 v4 v3))
                   v1)
                (coe
                   MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                   (\ v4 ->
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_268 v4 v2))
                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_268 v4 v3)))
                   v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.allocF
d_allocF_990 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocF_990 v0 v1 v2
  = coe
      du_allocG_1012 (coe v1)
      (coe
         du_backF_962
         (coe
            du_paramsOf_574
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v2)))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v2)))
      (coe d_graphOf_774 (coe v0) (coe v2))
-- Once.LinCore.VCode.Compile.Alloc._.allocC
d_allocC_1000 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocC_1000 ~v0 ~v1 ~v2 v3 = du_allocC_1000 v3
du_allocC_1000 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocC_1000 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         (\ v1 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 (\ v2 -> v2)
              (0 :: Integer) (coe du_colOf_820 (coe v0) (coe v1))))
      (coe
         MAlonzo.Code.Data.List.Base.du_foldr_216
         (coe
            (\ v1 ->
               MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                 (coe
                    addInt (coe (1 :: Integer))
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))))
         (coe (0 :: Integer)) (coe v0))
-- Once.LinCore.VCode.Compile.Alloc._.allocG
d_allocG_1012 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_Graph_706 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocG_1012 ~v0 v1 ~v2 v3 v4 = du_allocG_1012 v1 v3 v4
du_allocG_1012 ::
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_Graph_706 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocG_1012 v0 v1 v2
  = coe
      du_allocC_1000
      (coe
         du_colourAll_878 (coe v0) (coe v2)
         (coe du_backFirst_976 (coe v1) (coe d_names_716 (coe v2)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
