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
d_body_226 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
d_body_226 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VBlock.params
d_params_228 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 -> [AgdaAny]
d_params_228 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_180 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.blocks
d_blocks_244 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172]
d_blocks_244 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.entry
d_entry_246 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148
d_entry_246 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.frame
d_frame_248 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> Integer
d_frame_248 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_206 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.name
d_name_250 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_250 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_204 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.params
d_params_252 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> [AgdaAny]
d_params_252 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_208 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc._.VFun.retw
d_retw_254 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> Integer
d_retw_254 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_214 (coe v0)
-- Once.LinCore.VCode.Compile.Alloc.memN
d_memN_294 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> Bool
d_memN_294 ~v0 v1 = du_memN_294 v1
du_memN_294 :: Integer -> [Integer] -> Bool
du_memN_294 v0
  = coe
      MAlonzo.Code.Data.Bool.ListAction.du_any_14 (coe eqInt (coe v0))
-- Once.LinCore.VCode.Compile.Alloc.unionN
d_unionN_300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_unionN_300 ~v0 v1 v2 = du_unionN_300 v1 v2
du_unionN_300 :: [Integer] -> [Integer] -> [Integer]
du_unionN_300 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_foldr_216
      (coe
         (\ v2 v3 ->
            coe
              MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
              (coe du_memN_294 v2 v3) (coe v3)
              (coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v3))))
      (coe v1) (coe v0)
-- Once.LinCore.VCode.Compile.Alloc.minusN
d_minusN_310 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [Integer]
d_minusN_310 ~v0 v1 v2 = du_minusN_310 v1 v2
du_minusN_310 :: [Integer] -> [Integer] -> [Integer]
du_minusN_310 v0 v1
  = coe
      MAlonzo.Code.Data.List.Base.du_filter'7495'_674
      (\ v2 ->
         MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_294 v2 v1))
      v0
-- Once.LinCore.VCode.Compile.Alloc.useI
d_useI_318 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_useI_318 ~v0 v1 = du_useI_318 v1
du_useI_318 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_useI_318 v0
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
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v1 v2 v3
        -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v1 v2 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.defI
d_defI_320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_defI_320 ~v0 v1 = du_defI_320 v1
du_defI_320 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_defI_320 v0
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
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v1 v2 v3
        -> coe v3
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v1 v2 v3 v4
        -> coe v4
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfreec_130 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpush_134 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpop_138 v1
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vpushz_144 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.copyOf
d_copyOf_490 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
d_copyOf_490 ~v0 v1 = du_copyOf_490 v1
du_copyOf_490 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> [Integer]
du_copyOf_490 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Alloc.Edges
d_Edges_498 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Edges_498 = erased
-- Once.LinCore.VCode.Compile.Alloc.pairs
d_pairs_500 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_pairs_500 ~v0 v1 v2 = du_pairs_500 v1 v2
du_pairs_500 ::
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_pairs_500 v0 v1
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
d_jlive_516 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
d_jlive_516 ~v0 v1 v2 v3 v4 = du_jlive_516 v1 v2 v3 v4
du_jlive_516 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
du_jlive_516 v0 v1 v2 v3
  = coe
      du_unionN_300 (coe v3) (coe du_minusN_310 (coe v0 v2) (coe v1 v2))
-- Once.LinCore.VCode.Compile.Alloc.Walk.atCall
d_atCall_522 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [Integer] -> [Integer]
d_atCall_522 ~v0 ~v1 ~v2 v3 v4 = du_atCall_522 v3 v4
du_atCall_522 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [Integer] -> [Integer]
du_atCall_522 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v3 v4 v5
           -> coe du_minusN_310 (coe v1) (coe v5)
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v3 v4 v5 v6
           -> coe du_minusN_310 (coe v1) (coe v6)
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Alloc.Walk.atSig
d_atSig_546 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [Integer] -> [Integer]
d_atSig_546 ~v0 ~v1 ~v2 v3 v4 = du_atSig_546 v3 v4
du_atSig_546 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [Integer] -> [Integer]
du_atSig_546 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vop_94 v3 v4 v5
           -> coe du_minusN_310 (coe v1) (coe v5)
         _ -> coe v2)
-- Once.LinCore.VCode.Compile.Alloc.Walk.walkI
d_walkI_560 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walkI_560 ~v0 ~v1 ~v2 v3 v4 = du_walkI_560 v3 v4
du_walkI_560 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walkI_560 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
                      -> coe
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                           (coe
                              du_unionN_300 (coe du_useI_318 (coe v0))
                              (coe du_minusN_310 (coe v2) (coe du_defI_320 (coe v0))))
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_pairs_500 (coe du_defI_320 (coe v0))
                                    (coe du_minusN_310 (coe v2) (coe du_copyOf_490 (coe v0))))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                    (coe
                                       du_pairs_500 (coe du_defI_320 (coe v0))
                                       (coe du_defI_320 (coe v0)))
                                    (coe v4)))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                 (coe du_unionN_300 (coe du_atCall_522 (coe v0) (coe v2)) (coe v6))
                                 (coe du_unionN_300 (coe du_atSig_546 (coe v0) (coe v2)) (coe v7))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Walk.walk3
d_walk3_572 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walk3_572 ~v0 v1 v2 v3 = du_walk3_572 v1 v2 v3
du_walk3_572 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walk3_572 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 v3 v4
        -> coe
             du_walkI_560 (coe v3) (coe du_walk3_572 (coe v0) (coe v1) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe du_jlive_516 (coe v0) (coe v1) (coe v3) (coe v4))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v3 v4 v5 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_unionN_300
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe
                   du_unionN_300
                   (coe du_jlive_516 (coe v0) (coe v1) (coe v4) (coe v5))
                   (coe du_jlive_516 (coe v0) (coe v1) (coe v6) (coe v7))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_166 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_168
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Walk.walk
d_walk_594 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_walk_594 ~v0 v1 v2 v3 = du_walk_594 v1 v2 v3
du_walk_594 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_walk_594 v0 v1 v2
  = coe du_liveOf_602 (coe du_walk3_572 (coe v0) (coe v1) (coe v2))
-- Once.LinCore.VCode.Compile.Alloc.Walk._.liveOf
d_liveOf_602 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_liveOf_602 ~v0 ~v1 ~v2 ~v3 v4 = du_liveOf_602 v4
du_liveOf_602 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_liveOf_602 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Walk.cross
d_cross_608 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> [Integer]
d_cross_608 ~v0 v1 v2 v3 = du_cross_608 v1 v2 v3
du_cross_608 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> [Integer]
du_cross_608 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe du_walk3_572 (coe v0) (coe v1) (coe v2))))
-- Once.LinCore.VCode.Compile.Alloc.Walk.xcross
d_xcross_612 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> [Integer]
d_xcross_612 ~v0 v1 v2 v3 = du_xcross_612 v1 v2 v3
du_xcross_612 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> [Integer]
du_xcross_612 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe du_walk3_572 (coe v0) (coe v1) (coe v2))))
-- Once.LinCore.VCode.Compile.Alloc.blockAt
d_blockAt_616 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172
d_blockAt_616 ~v0 v1 v2 = du_blockAt_616 v1 v2
du_blockAt_616 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172
du_blockAt_616 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_blockAt_616 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.lookupL
d_lookupL_630 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [[Integer]] -> Integer -> [Integer]
d_lookupL_630 ~v0 v1 v2 = du_lookupL_630 v1 v2
du_lookupL_630 :: [[Integer]] -> Integer -> [Integer]
du_lookupL_630 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             0 -> coe v2
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_lookupL_630 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.paramsOf
d_paramsOf_644 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  Integer -> [Integer]
d_paramsOf_644 ~v0 v1 v2 = du_paramsOf_644 v1 v2
du_paramsOf_644 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  Integer -> [Integer]
du_paramsOf_644 v0 v1
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v2 ->
         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_180 (coe v2))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe du_blockAt_616 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.Alloc.eqN
d_eqN_650 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> Bool
d_eqN_650 ~v0 v1 v2 = du_eqN_650 v1 v2
du_eqN_650 :: [Integer] -> [Integer] -> Bool
du_eqN_650 v0 v1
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
                    (coe eqInt (coe v2) (coe v4)) (coe du_eqN_650 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.eqL
d_eqL_660 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [[Integer]] -> [[Integer]] -> Bool
d_eqL_660 ~v0 v1 v2 = du_eqL_660 v1 v2
du_eqL_660 :: [[Integer]] -> [[Integer]] -> Bool
du_eqL_660 v0 v1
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
                    (coe du_eqN_650 (coe v2) (coe v4))
                    (coe du_eqL_660 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.liveIns
d_liveIns_670 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  Integer -> [[Integer]] -> [[Integer]]
d_liveIns_670 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe v3
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                du_nextOr_686 (coe v0) (coe v1) (coe v4) (coe v3)
                (coe
                   MAlonzo.Code.Data.List.Base.du_map_22
                   (coe
                      (\ v5 ->
                         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                           (coe
                              du_walk_594 (coe du_lookupL_630 (coe v3))
                              (coe du_paramsOf_644 (coe v1))
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182 (coe v5)))))
                   (coe v1)))
-- Once.LinCore.VCode.Compile.Alloc._.nextOr
d_nextOr_686 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  Integer ->
  [[Integer]] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  Integer -> [[Integer]] -> [[Integer]] -> [[Integer]]
d_nextOr_686 v0 ~v1 ~v2 ~v3 v4 v5 v6 v7
  = du_nextOr_686 v0 v4 v5 v6 v7
du_nextOr_686 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  Integer -> [[Integer]] -> [[Integer]] -> [[Integer]]
du_nextOr_686 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_eqL_660 (coe v3) (coe v4)) (coe v4)
      (coe d_liveIns_670 (coe v0) (coe v1) (coe v2) (coe v4))
-- Once.LinCore.VCode.Compile.Alloc.copyPair
d_copyPair_698 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_copyPair_698 ~v0 v1 = du_copyPair_698 v1
du_copyPair_698 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_copyPair_698 v0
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
d_zipP_706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_zipP_706 ~v0 v1 v2 = du_zipP_706 v1 v2
du_zipP_706 ::
  [Integer] -> [Integer] -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_zipP_706 v0 v1
  = case coe v0 of
      [] -> coe v0
      (:) v2 v3
        -> case coe v1 of
             [] -> coe v1
             (:) v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v4))
                    (coe du_zipP_706 (coe v3) (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.movesC
d_movesC_722 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_movesC_722 ~v0 v1 v2 = du_movesC_722 v1 v2
du_movesC_722 ::
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_movesC_722 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_copyPair_698 (coe v2))
             (coe du_movesC_722 (coe v0) (coe v3))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 v2 v3
        -> coe du_zipP_706 (coe v3) (coe v0 v2)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v2 v3 v4 v5 v6
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe du_zipP_706 (coe v4) (coe v0 v3))
             (coe du_zipP_706 (coe v6) (coe v0 v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_166 v2
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_168
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.namesC
d_namesC_754 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> [Integer]
d_namesC_754 ~v0 v1 = du_namesC_754 v1
du_namesC_754 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 -> [Integer]
du_namesC_754 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 v1 v2
        -> coe
             du_unionN_300 (coe du_useI_318 (coe v1))
             (coe
                du_unionN_300 (coe du_defI_320 (coe v1))
                (coe du_namesC_754 (coe v2)))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 v1 v2 -> coe v2
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v1 v2 v3 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v3) (coe v5))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_166 v1 -> coe v1
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_168
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph
d_Graph_776 a0 = ()
data T_Graph_776
  = C_graph_798 [Integer] [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
                [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] [Integer] [Integer]
-- Once.LinCore.VCode.Compile.Alloc.Graph.names
d_names_788 :: T_Graph_776 -> [Integer]
d_names_788 v0
  = case coe v0 of
      C_graph_798 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph.confl
d_confl_790 ::
  T_Graph_776 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_confl_790 v0
  = case coe v0 of
      C_graph_798 v1 v2 v3 v4 v5 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph.moves
d_moves_792 ::
  T_Graph_776 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_moves_792 v0
  = case coe v0 of
      C_graph_798 v1 v2 v3 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph.cross
d_cross_794 :: T_Graph_776 -> [Integer]
d_cross_794 v0
  = case coe v0 of
      C_graph_798 v1 v2 v3 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.Graph.xcross
d_xcross_796 :: T_Graph_776 -> [Integer]
d_xcross_796 v0
  = case coe v0 of
      C_graph_798 v1 v2 v3 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.blkG
d_blkG_800 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blkG_800 ~v0 v1 v2 v3 v4 = du_blkG_800 v1 v2 v3 v4
du_blkG_800 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_blkG_800 v0 v1 v2 v3
  = case coe v3 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v3))
      (:) v4 v5
        -> coe
             du_blkStep_822 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe
                du_walk_594 (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182 (coe v4)))
             (coe
                du_blkG_800 (coe v0) (coe v1)
                (coe addInt (coe (1 :: Integer)) (coe v2)) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc._.blkStep
d_blkStep_822 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_blkStep_822 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10 v11
  = du_blkStep_822 v6 v7 v8 v9 v10 v11
du_blkStep_822 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_blkStep_822 v0 v1 v2 v3 v4 v5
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
                                 du_pairs_500
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_180 (coe v3))
                                 (coe v0 v2))
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_pairs_500
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_180 (coe v3))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_180
                                       (coe v3)))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v7)
                                    (coe v8))))
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_movesC_722 (coe v1)
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182 (coe v3)))
                                 (coe v10))
                              (coe
                                 du_unionN_300
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_180 (coe v3))
                                 (coe
                                    du_unionN_300
                                    (coe
                                       du_namesC_754
                                       (coe
                                          MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182
                                          (coe v3)))
                                    (coe v11))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.livesF
d_livesF_840 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> [[Integer]]
d_livesF_840 v0 v1
  = coe
      d_liveIns_670 (coe v0)
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v1))
      (coe
         addInt
         (coe
            addInt (coe (2 :: Integer))
            (coe
               MAlonzo.Code.Data.List.Base.du_length_268
               (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v1))))
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v1))))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe (\ v2 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v1)))
-- Once.LinCore.VCode.Compile.Alloc.graphOf
d_graphOf_848 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 -> T_Graph_776
d_graphOf_848 v0 v1
  = coe du_graphL_890 (coe v1) (coe d_livesF_840 (coe v0) (coe v1))
-- Once.LinCore.VCode.Compile.Alloc._.graphW
d_graphW_856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Graph_776
d_graphW_856 ~v0 ~v1 v2 v3 v4 v5 v6 = du_graphW_856 v2 v3 v4 v5 v6
du_graphW_856 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_Graph_776
du_graphW_856 v0 v1 v2 v3 v4
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> case coe v8 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
                      -> coe
                           C_graph_798
                           (coe
                              du_unionN_300
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_208 (coe v0))
                              (coe
                                 du_unionN_300
                                 (coe
                                    du_namesC_754
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210 (coe v0)))
                                 (coe v10)))
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 du_pairs_500
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_208 (coe v0))
                                 (coe v5))
                              (coe
                                 MAlonzo.Code.Data.List.Base.du__'43''43'__32
                                 (coe
                                    du_pairs_500
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_208 (coe v0))
                                    (coe
                                       MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_208
                                       (coe v0)))
                                 (coe
                                    MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v6)
                                    (coe v7))))
                           (coe
                              MAlonzo.Code.Data.List.Base.du__'43''43'__32
                              (coe
                                 du_movesC_722 (coe v2)
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210 (coe v0)))
                              (coe v9))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_foldr_216
                              (coe
                                 (\ v11 ->
                                    coe
                                      du_unionN_300
                                      (coe
                                         du_cross_608 (coe v1) (coe v2)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182
                                            (coe v11)))))
                              (coe
                                 du_cross_608 (coe v1) (coe v2)
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210 (coe v0)))
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0)))
                           (coe
                              MAlonzo.Code.Data.List.Base.du_foldr_216
                              (coe
                                 (\ v11 ->
                                    coe
                                      du_unionN_300
                                      (coe
                                         du_xcross_612 (coe v1) (coe v2)
                                         (coe
                                            MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182
                                            (coe v11)))))
                              (coe
                                 du_xcross_612 (coe v1) (coe v2)
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210 (coe v0)))
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc._.graphP
d_graphP_882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  (Integer -> [Integer]) -> (Integer -> [Integer]) -> T_Graph_776
d_graphP_882 ~v0 ~v1 v2 v3 v4 = du_graphP_882 v2 v3 v4
du_graphP_882 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  (Integer -> [Integer]) -> (Integer -> [Integer]) -> T_Graph_776
du_graphP_882 v0 v1 v2
  = coe
      du_graphW_856 (coe v0) (coe v1) (coe v2)
      (coe
         du_walk_594 (coe v1) (coe v2)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_210 (coe v0)))
      (coe
         du_blkG_800 (coe v1) (coe v2) (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0)))
-- Once.LinCore.VCode.Compile.Alloc._.graphL
d_graphL_890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  [[Integer]] -> T_Graph_776
d_graphL_890 ~v0 ~v1 v2 v3 = du_graphL_890 v2 v3
du_graphL_890 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  [[Integer]] -> T_Graph_776
du_graphL_890 v0 v1
  = coe
      du_graphP_882 (coe v0) (coe du_lookupL_630 (coe v1))
      (coe
         du_paramsOf_644
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v0)))
-- Once.LinCore.VCode.Compile.Alloc.Col
d_Col_896 :: MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 -> ()
d_Col_896 = erased
-- Once.LinCore.VCode.Compile.Alloc.colOf
d_colOf_898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe Integer
d_colOf_898 ~v0 v1 v2 = du_colOf_898 v1 v2
du_colOf_898 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> Maybe Integer
du_colOf_898 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                    (coe eqInt (coe v4) (coe v1))
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5))
                    (coe du_colOf_898 (coe v3) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.ends
d_ends_910 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
d_ends_910 ~v0 v1 v2 = du_ends_910 v1 v2
du_ends_910 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Integer -> [Integer]
du_ends_910 v0 v1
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
d_colours_918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [Integer] -> [Integer]
d_colours_918 ~v0 v1 v2 = du_colours_918 v1 v2
du_colours_918 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [Integer] -> [Integer]
du_colours_918 v0 v1
  = case coe v1 of
      [] -> coe v1
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v4 ->
                coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4)
                  (coe du_colours_918 (coe v0) (coe v3)))
             (coe du_colours_918 (coe v0) (coe v3))
             (coe du_colOf_898 (coe v0) (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.leastFree
d_leastFree_930 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer
d_leastFree_930 ~v0 v1 = du_leastFree_930 v1
du_leastFree_930 :: [Integer] -> Integer
du_leastFree_930 v0
  = coe
      du_go_938 (coe v0) (coe (0 :: Integer))
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Data.List.Base.du_length_268 v0))
-- Once.LinCore.VCode.Compile.Alloc._.go
d_go_938 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [Integer] -> Integer -> Integer -> Integer
d_go_938 ~v0 v1 v2 v3 = du_go_938 v1 v2 v3
du_go_938 :: [Integer] -> Integer -> Integer -> Integer
du_go_938 v0 v1 v2
  = case coe v2 of
      0 -> coe v1
      _ -> let v3 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe du_memN_294 v1 v0)
                (coe
                   du_go_938 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                   (coe v3))
                (coe v1))
-- Once.LinCore.VCode.Compile.Alloc.pickFree
d_pickFree_946 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> [Integer] -> Integer
d_pickFree_946 ~v0 v1 v2 v3 = du_pickFree_946 v1 v2 v3
du_pickFree_946 :: Integer -> [Integer] -> [Integer] -> Integer
du_pickFree_946 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         ltInt
         (coe
            du_leastFree_930
            (coe
               MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v1) (coe v2)))
         (coe v0))
      (coe
         du_leastFree_930
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v1) (coe v2)))
      (coe du_leastFree_930 (coe v1))
-- Once.LinCore.VCode.Compile.Alloc.pick
d_pick_954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer -> [Integer] -> [Integer] -> [Integer] -> Integer
d_pick_954 ~v0 v1 v2 v3 v4 = du_pick_954 v1 v2 v3 v4
du_pick_954 ::
  Integer -> [Integer] -> [Integer] -> [Integer] -> Integer
du_pick_954 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe du_pickFree_946 (coe v0) (coe v1) (coe v2)
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe du_memN_294 v4 v1)
             (coe du_pick_954 (coe v0) (coe v1) (coe v2) (coe v5)) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.wantM
d_wantM_972 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_776 -> [Integer] -> Integer -> [Integer]
d_wantM_972 ~v0 v1 v2 v3 v4 = du_wantM_972 v1 v2 v3 v4
du_wantM_972 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_776 -> [Integer] -> Integer -> [Integer]
du_wantM_972 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_memN_294 v3 v2)
      (coe
         MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
         (\ v4 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            du_colours_918 (coe v0)
            (coe du_ends_910 (coe d_moves_792 (coe v1)) (coe v3)))
         (coe du_colOf_898 (coe v0) (coe v3)))
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.LinCore.VCode.Compile.Alloc.wanted
d_wanted_984 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_776 -> [Integer] -> Integer -> [Integer]
d_wanted_984 ~v0 v1 v2 v3 v4 = du_wanted_984 v1 v2 v3 v4
du_wanted_984 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  T_Graph_776 -> [Integer] -> Integer -> [Integer]
du_wanted_984 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246
      (coe du_wantM_972 (coe v0) (coe v1) (coe v2))
      (coe du_ends_910 (coe d_confl_790 (coe v1)) (coe v3))
-- Once.LinCore.VCode.Compile.Alloc.colourAll
d_colourAll_994 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  T_Graph_776 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_colourAll_994 ~v0 v1 v2 v3 v4 v5 v6
  = du_colourAll_994 v1 v2 v3 v4 v5 v6
du_colourAll_994 ::
  Integer ->
  Integer ->
  T_Graph_776 ->
  [Integer] ->
  [Integer] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_colourAll_994 v0 v1 v2 v3 v4 v5
  = case coe v4 of
      [] -> coe v5
      (:) v6 v7
        -> coe
             du_colourAll_994 (coe v0) (coe v1) (coe v2) (coe v3) (coe v7)
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6)
                   (coe
                      du_pick_954 (coe v0)
                      (coe
                         MAlonzo.Code.Data.List.Base.du__'43''43'__32
                         (coe
                            du_colours_918 (coe v5)
                            (coe du_ends_910 (coe d_confl_790 (coe v2)) (coe v6)))
                         (coe
                            MAlonzo.Code.Data.List.Base.du__'43''43'__32
                            (coe
                               MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                               (coe du_memN_294 v6 (d_cross_794 (coe v2)))
                               (coe MAlonzo.Code.Data.List.Base.d_upTo_402 v0)
                               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                            (coe
                               MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                               (coe du_memN_294 v6 (d_xcross_796 (coe v2)))
                               (coe
                                  MAlonzo.Code.Data.List.Base.d_upTo_402
                                  (MAlonzo.Code.Data.Nat.Base.d__'8851'__236 (coe v1) (coe v0)))
                               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
                      (coe du_wanted_984 (coe v5) (coe v2) (coe v3) (coe v6))
                      (coe
                         du_colours_918 (coe v5)
                         (coe du_ends_910 (coe d_moves_792 (coe v2)) (coe v6)))))
                (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.backE
d_backE_1024 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  Integer ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_backE_1024 ~v0 v1 v2 v3 v4 = du_backE_1024 v1 v2 v3 v4
du_backE_1024 ::
  (Integer -> [Integer]) ->
  Integer ->
  Integer -> [Integer] -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_backE_1024 v0 v1 v2 v3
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
d_cat2_1034 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_cat2_1034 ~v0 v1 v2 = du_cat2_1034 v1 v2
du_cat2_1034 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_cat2_1034 v0 v1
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
d_backC_1044 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_backC_1044 ~v0 v1 v2 v3 = du_backC_1044 v1 v2 v3
du_backC_1044 ::
  (Integer -> [Integer]) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_148 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_backC_1044 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__152 v3 v4
        -> coe du_backC_1044 (coe v0) (coe v1) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_156 v3 v4
        -> coe du_backE_1024 (coe v0) (coe v1) (coe v3) (coe v4)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_164 v3 v4 v5 v6 v7
        -> coe
             du_cat2_1034
             (coe du_backE_1024 (coe v0) (coe v1) (coe v4) (coe v5))
             (coe du_backE_1024 (coe v0) (coe v1) (coe v6) (coe v7))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_166 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_168
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.backF
d_backF_1086 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_backF_1086 ~v0 v1 v2 v3 = du_backF_1086 v1 v2 v3
du_backF_1086 ::
  (Integer -> [Integer]) ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_172] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_backF_1086 v0 v1 v2
  = case coe v2 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v2)
      (:) v3 v4
        -> coe
             du_cat2_1034
             (coe
                du_backC_1044 (coe v0) (coe v1)
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_182 (coe v3)))
             (coe
                du_backF_1086 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.backFirst
d_backFirst_1100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [Integer] -> [Integer]
d_backFirst_1100 ~v0 v1 v2 = du_backFirst_1100 v1 v2
du_backFirst_1100 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [Integer] -> [Integer]
du_backFirst_1100 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe
                MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                (\ v4 -> coe du_memN_294 v4 v2) v1)
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe
                   MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                   (\ v4 ->
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_294 v4 v2))
                        (coe du_memN_294 v4 v3))
                   v1)
                (coe
                   MAlonzo.Code.Data.List.Base.du_filter'7495'_674
                   (\ v4 ->
                      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_294 v4 v2))
                        (coe MAlonzo.Code.Data.Bool.Base.d_not_22 (coe du_memN_294 v4 v3)))
                   v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Alloc.allocF
d_allocF_1114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocF_1114 v0 v1 v2 v3
  = coe
      du_allocG_1138 (coe v1) (coe v2)
      (coe
         du_backF_1086
         (coe
            du_paramsOf_644
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v3)))
         (coe (0 :: Integer))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_212 (coe v3)))
      (coe d_graphOf_848 (coe v0) (coe v3))
-- Once.LinCore.VCode.Compile.Alloc._.allocC
d_allocC_1126 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocC_1126 ~v0 ~v1 ~v2 ~v3 v4 = du_allocC_1126 v4
du_allocC_1126 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocC_1126 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         (\ v1 ->
            coe
              MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 (\ v2 -> v2)
              (0 :: Integer) (coe du_colOf_898 (coe v0) (coe v1))))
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
d_allocG_1138 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_Graph_776 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_allocG_1138 ~v0 v1 v2 ~v3 v4 v5 = du_allocG_1138 v1 v2 v4 v5
du_allocG_1138 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_Graph_776 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_allocG_1138 v0 v1 v2 v3
  = coe
      du_allocC_1126
      (coe
         du_colourAll_994 (coe v0) (coe v1) (coe v3)
         (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v2))
         (coe du_backFirst_1100 (coe v2) (coe d_names_788 (coe v3)))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
