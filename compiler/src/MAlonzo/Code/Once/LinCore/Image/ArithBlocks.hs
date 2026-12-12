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

module MAlonzo.Code.Once.LinCore.Image.ArithBlocks where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Membership.Propositional.Properties
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Once.Arith.Machine.IR
import qualified MAlonzo.Code.Once.Arith.Machine.Rewrite
import qualified MAlonzo.Code.Once.Arith.SigOp.Compare
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.Image.ArithBlocks._.Sig
d_Sig_14 a0 a1 = ()
-- Once.LinCore.Image.ArithBlocks._.Sig.info
d_info_20 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_20 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.Image.ArithBlocks._.Sig.sA
d_sA_22 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_22 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.Image.ArithBlocks._.Sig.sB
d_sB_24 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_24 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.Image.ArithBlocks._.Univ
d_Univ_32 a0 a1 = ()
-- Once.LinCore.Image.ArithBlocks._.Univ.cts
d_cts_38 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_cts_38 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_cts_2660 (coe v0)
-- Once.LinCore.Image.ArithBlocks._.Univ.cts⊆
d_cts'8838'_40 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_cts'8838'_40 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_cts'8838'_2664 (coe v0)
-- Once.LinCore.Image.ArithBlocks._.Univ.keys
d_keys_42 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_keys_42 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_keys_2650 (coe v0)
-- Once.LinCore.Image.ArithBlocks._.Univ.lct
d_lct_44 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Bool
d_lct_44 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_lct_2670 (coe v0)
-- Once.LinCore.Image.ArithBlocks._.Univ.nus
d_nus_46 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nus_46 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_nus_2654 (coe v0)
-- Once.LinCore.Image.ArithBlocks._.Univ.obs
d_obs_48 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_obs_48 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_obs_2656 (coe v0)
-- Once.LinCore.Image.ArithBlocks._.Univ.ops
d_ops_50 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682]
d_ops_50 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_2658 (coe v0)
-- Once.LinCore.Image.ArithBlocks._.Univ.tys
d_tys_52 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_tys_52 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.d_tys_2652 (coe v0)
-- Once.LinCore.Image.ArithBlocks._.Univ.tys-cl
d_tys'45'cl_54 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_tys'45'cl_54 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_tys'45'cl_2668 (coe v0)
-- Once.LinCore.Image.ArithBlocks.own
d_own_60 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  [MAlonzo.Code.Once.Arith.Machine.IR.T_ArithBlock_58]
d_own_60 ~v0 ~v1 ~v2 ~v3 v4 = du_own_60 v4
du_own_60 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  [MAlonzo.Code.Once.Arith.Machine.IR.T_ArithBlock_58]
du_own_60 v0
  = case coe v0 of
      MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v1 v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.Arith.Machine.IR.C_mk'45'block_72 (coe v1)
                (coe v2) (coe v3))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.SigOp.Info.C_ffiV_88
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.SigOp.Info.C_callsV_90
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.SigOp.Info.C_emitsV_92
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.SigOp.Info.C_haltsV_94
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.SigOp.Info.C_primV_96 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Image.ArithBlocks.opBlks
d_opBlks_68 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.Arith.Machine.IR.T_ArithBlock_58]
d_opBlks_68 ~v0 ~v1 v2 = du_opBlks_68 v2
du_opBlks_68 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.Arith.Machine.IR.T_ArithBlock_58]
du_opBlks_68 v0
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         du_own_60
         (coe
            MAlonzo.Code.Once.SigOp.Info.d_sem_118
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0))))
      (coe
         MAlonzo.Code.Once.Arith.Machine.Rewrite.du_sigop'45'blocks_200
         (coe
            MAlonzo.Code.Once.Arith.SigOp.Compare.du_cmp'45'of_18
            (coe
               MAlonzo.Code.Once.SigOp.Info.d_sem_118
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)))))
-- Once.LinCore.Image.ArithBlocks.imageBlocks
d_imageBlocks_72 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  [MAlonzo.Code.Once.Arith.Machine.IR.T_ArithBlock_58]
d_imageBlocks_72 ~v0 ~v1 v2 = du_imageBlocks_72 v2
du_imageBlocks_72 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_2626 ->
  [MAlonzo.Code.Once.Arith.Machine.IR.T_ArithBlock_58]
du_imageBlocks_72 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_concatMap_246 (coe du_opBlks_68)
      (coe MAlonzo.Code.Once.LinCore.Image.Universe.d_ops_2658 (coe v0))
-- Once.LinCore.Image.ArithBlocks.op-blocks
d_op'45'blocks_82 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Once.Arith.Machine.IR.T_ArithBlock_58 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_op'45'blocks_82 ~v0 ~v1 v2 ~v3 v4 ~v5 v6
  = du_op'45'blocks_82 v2 v4 v6
du_op'45'blocks_82 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_op'45'blocks_82 v0 v1 v2
  = case coe v0 of
      (:) v3 v4
        -> case coe v1 of
             MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 v7
               -> coe
                    MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45''43''43''8314''737'_194
                    (coe du_opBlks_68 (coe v3)) v2
             MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v7
               -> coe
                    MAlonzo.Code.Data.List.Membership.Propositional.Properties.du_'8712''45''43''43''8314''691'_200
                    (coe du_opBlks_68 (coe v3))
                    (coe
                       MAlonzo.Code.Data.List.Base.du_concatMap_246 (coe du_opBlks_68)
                       (coe v4))
                    (coe du_op'45'blocks_82 (coe v4) (coe v7) (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
