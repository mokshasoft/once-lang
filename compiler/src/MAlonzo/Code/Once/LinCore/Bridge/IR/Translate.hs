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

module MAlonzo.Code.Once.LinCore.Bridge.IR.Translate where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.CanonicalName
import qualified MAlonzo.Code.Once.Denotation.Program
import qualified MAlonzo.Code.Once.IR
import qualified MAlonzo.Code.Once.IRTy
import qualified MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Float.Decimal
import qualified MAlonzo.Code.Once.Spec.Grade
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.Bridge.IR.Translate._._∋[_]_
d__'8715''91'_'93'__14 a0 a1 a2 a3 = ()
-- Once.LinCore.Bridge.IR.Translate._.Cx
d_Cx_44 a0 = ()
-- Once.LinCore.Bridge.IR.Translate._.Gr
d_Gr_56 a0 = ()
-- Once.LinCore.Bridge.IR.Translate._.Kd
d_Kd_64 a0 = ()
-- Once.LinCore.Bridge.IR.Translate._.LF
d_LF_72 a0 = ()
-- Once.LinCore.Bridge.IR.Translate._.LF∙
d_LF'8729'_74 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_74 ~v0 = du_LF'8729'_74
du_LF'8729'_74 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_74
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.Bridge.IR.Translate._.LTy
d_LTy_78 a0 = ()
-- Once.LinCore.Bridge.IR.Translate._.Sg
d_Sg_100 a0 = ()
-- Once.LinCore.Bridge.IR.Translate._.Sig
d_Sig_104 a0 = ()
-- Once.LinCore.Bridge.IR.Translate._.flat
d_flat_168 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
d_flat_168 ~v0 = du_flat_168
du_flat_168 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10
du_flat_168 = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_flat_608
-- Once.LinCore.Bridge.IR.Translate._.⌜_⌝
d_'8988'_'8989'_438 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_'8988'_'8989'_438 ~v0 = du_'8988'_'8989'_438
du_'8988'_'8989'_438 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_FTy_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_'8988'_'8989'_438
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
-- Once.LinCore.Bridge.IR.Translate._.Sg.cod
d_cod_658 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cod_658 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_cod_726 (coe v0)
-- Once.LinCore.Bridge.IR.Translate._.Sg.dom
d_dom_660 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_dom_660 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_dom_724 (coe v0)
-- Once.LinCore.Bridge.IR.Translate._.Sg.env
d_env_662 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_env_662 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_env_722 (coe v0)
-- Once.LinCore.Bridge.IR.Translate._.Sg.gr
d_gr_664 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
d_gr_664 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_gr_720 (coe v0)
-- Once.LinCore.Bridge.IR.Translate._.Sg.kd
d_kd_666 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Kd_152
d_kd_666 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_kd_718 (coe v0)
-- Once.LinCore.Bridge.IR.Translate._.Sig.info
d_info_670 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_670 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.Bridge.IR.Translate._.Sig.sA
d_sA_672 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_672 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.Bridge.IR.Translate._.Sig.sB
d_sB_674 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_674 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.Bridge.IR.Translate.P.BlkIR
d_BlkIR_768 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.Bridge.IR.Translate.P.GdIR
d_GdIR_774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766 -> ()
d_GdIR_774 = erased
-- Once.LinCore.Bridge.IR.Translate.P.IR
d_IR_776 a0 a1 a2 a3 = ()
-- Once.LinCore.Bridge.IR.Translate.P.InS
d_InS_780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_InS_780 ~v0 = du_InS_780
du_InS_780 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_InS_780
  = coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_InS_1226
-- Once.LinCore.Bridge.IR.Translate.P.Prog
d_Prog_786 a0 a1 = ()
-- Once.LinCore.Bridge.IR.Translate.P.copyIn
d_copyIn_796 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_copyIn_796 ~v0 v1 v2 ~v3 v4 = du_copyIn_796 v1 v2 v4
du_copyIn_796 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_copyIn_796 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
         (coe v1))
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v2)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892))
-- Once.LinCore.Bridge.IR.Translate.P.dropl
d_dropl_800 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_dropl_800 ~v0 ~v1 ~v2 v3 = du_dropl_800 v3
du_dropl_800 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_dropl_800 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v0))
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul_886)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_drop_932)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
-- Once.LinCore.Bridge.IR.Translate.P.inco
d_inco_850 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_inco_850 ~v0 = du_inco_850
du_inco_850 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_inco_850 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_inco_1234 v1
-- Once.LinCore.Bridge.IR.Translate.P.k-copyIn
d_k'45'copyIn_858 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'copyIn_858 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_k'45'copyIn_858 v5
du_k'45'copyIn_858 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'copyIn_858 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lift_1446 v0)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'copy_1498)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul'8315'_1274))
-- Once.LinCore.Bridge.IR.Translate.P.k-dropl
d_k'45'dropl_860 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'dropl_860 ~v0 ~v1 ~v2 ~v3 = du_k'45'dropl_860
du_k'45'dropl_860 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'dropl_860
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul_1268)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'drop_1314)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220))
-- Once.LinCore.Bridge.IR.Translate.P.k-inco
d_k'45'inco_862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'inco_862 ~v0 = du_k'45'inco_862
du_k'45'inco_862 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'inco_862 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_k'45'inco_1242 v1
-- Once.LinCore.Bridge.IR.Translate.P.k-mapL
d_k'45'mapL_864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'mapL_864 ~v0 = du_k'45'mapL_864
du_k'45'mapL_864 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'mapL_864 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_k'45'mapL_1198 v4
      v6
-- Once.LinCore.Bridge.IR.Translate.P.k-withE
d_k'45'withE_866 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_k'45'withE_866 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_k'45'withE_866 v5
du_k'45'withE_866 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_k'45'withE_866 v0
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lift_1446 v0)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8728'_1234
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45''8855'_1250
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'snd_1470
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'copy_1498))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'id_1220))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_k'45'lul'8315'_1274))
-- Once.LinCore.Bridge.IR.Translate.P.mapL
d_mapL_868 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_mapL_868 ~v0 = du_mapL_868
du_mapL_868 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_mapL_868 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_mapL_1158 v3 v4
      v5
-- Once.LinCore.Bridge.IR.Translate.P.tr
d_tr_876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_tr_876 ~v0 = du_tr_876
du_tr_876 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_tr_876 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_tr_1252 v1 v2 v3
-- Once.LinCore.Bridge.IR.Translate.P.tr-blk
d_tr'45'blk_878 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_BlkIR_772 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
d_tr'45'blk_878 ~v0 = du_tr'45'blk_878
du_tr'45'blk_878 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_BlkIR_772 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Blk_828
du_tr'45'blk_878 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_tr'45'blk_1262 v1
      v2 v3 v4
-- Once.LinCore.Bridge.IR.Translate.P.tr-def
d_tr'45'def_880 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766 ->
  AgdaAny -> AgdaAny
d_tr'45'def_880 ~v0 = du_tr'45'def_880
du_tr'45'def_880 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766 ->
  AgdaAny -> AgdaAny
du_tr'45'def_880 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_tr'45'def_1366 v0
      v2 v3 v4 v5
-- Once.LinCore.Bridge.IR.Translate.P.tr-gd
d_tr'45'gd_882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766 ->
  AgdaAny -> AgdaAny
d_tr'45'gd_882 ~v0 = du_tr'45'gd_882
du_tr'45'gd_882 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766 ->
  AgdaAny -> AgdaAny
du_tr'45'gd_882 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_tr'45'gd_1276 v0
      v2 v3 v4 v5 v6
-- Once.LinCore.Bridge.IR.Translate.P.trP
d_trP_884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_Prog_1340 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2510
d_trP_884 ~v0 = du_trP_884
du_trP_884 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_Prog_1340 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2510
du_trP_884
  = coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.du_trP_1372
-- Once.LinCore.Bridge.IR.Translate.P.withE
d_withE_886 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
d_withE_886 ~v0 v1 v2 ~v3 v4 = du_withE_886 v1 v2 v4
du_withE_886 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818
du_withE_886 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v0)
         (coe v1))
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_blift_1052 v2)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8728'l__856
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v1))
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'l__868
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_bsnd_1072
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_bcopy_1094))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lid_846))
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_lul'8315'_892))
-- Once.LinCore.Bridge.IR.Translate.grade
d_grade_988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Grade.T_Purity_40 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
d_grade_988 ~v0 v1 = du_grade_988 v1
du_grade_988 ::
  MAlonzo.Code.Once.Spec.Grade.T_Purity_40 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
du_grade_988 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Grade.C_fin_42 v1
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
      MAlonzo.Code.Once.Spec.Grade.C_eff_44
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.⟪_⟫
d_'10218'_'10219'_990 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_'10218'_'10219'_990 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.IRTy.C_Unit_16
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182
      MAlonzo.Code.Once.IRTy.C_Void_18
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Zero_184
      MAlonzo.Code.Once.IRTy.C__'42'__20 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
             (coe d_'10218'_'10219'_990 (coe v0) (coe v2))
             (coe d_'10218'_'10219'_990 (coe v0) (coe v3))
      MAlonzo.Code.Once.IRTy.C__'43'__22 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188
             (coe d_'10218'_'10219'_990 (coe v0) (coe v2))
             (coe d_'10218'_'10219'_990 (coe v0) (coe v3))
      MAlonzo.Code.Once.IRTy.C__'8667''91'_'93'__24 v2 v3 v4
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_many_156)
             (coe du_grade_988 (coe v3))
             (coe d_'10218'_'10219'_990 (coe v0) (coe v2))
             (coe d_'10218'_'10219'_990 (coe v0) (coe v4))
      MAlonzo.Code.Once.IRTy.C_μ'45'type_26 v2
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196
             (coe d_lf_992 (coe v0) (coe v2))
      MAlonzo.Code.Once.IRTy.C_ν'45'type_28 v2
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Nu_194
             (coe d_lf_992 (coe v0) (coe v2))
      MAlonzo.Code.Once.IRTy.C_Int_30
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
             (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)
      MAlonzo.Code.Once.IRTy.C_Float_32
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
             (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.lf
d_lf_992 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.IRTy.T_IRFunctor_4 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_lf_992 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.IRTy.C_K_8 v2 -> coe d_lfK_994 (coe v0) (coe v2)
      MAlonzo.Code.Once.IRTy.C_Id_10
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Idf_138
      MAlonzo.Code.Once.IRTy.C__'8853'__12 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
             (coe d_lf_992 (coe v0) (coe v2)) (coe d_lf_992 (coe v0) (coe v3))
      MAlonzo.Code.Once.IRTy.C__'8855'__14 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
             (coe d_lf_992 (coe v0) (coe v2)) (coe d_lf_992 (coe v0) (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.lfK
d_lfK_994 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_lfK_994 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.IRTy.C_Unit_16
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kone_140
      MAlonzo.Code.Once.IRTy.C_Void_18
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kzero_142
      MAlonzo.Code.Once.IRTy.C__'42'__20 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855'f__150
             (coe d_lfK_994 (coe v0) (coe v2)) (coe d_lfK_994 (coe v0) (coe v3))
      MAlonzo.Code.Once.IRTy.C__'43'__22 v2 v3
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853'f__148
             (coe d_lfK_994 (coe v0) (coe v2)) (coe d_lfK_994 (coe v0) (coe v3))
      MAlonzo.Code.Once.IRTy.C__'8667''91'_'93'__24 v2 v3 v4
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kzero_142
      MAlonzo.Code.Once.IRTy.C_μ'45'type_26 v2
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kμ_146
             (coe d_lf_992 (coe v0) (coe v2))
      MAlonzo.Code.Once.IRTy.C_ν'45'type_28 v2
        -> coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kzero_142
      MAlonzo.Code.Once.IRTy.C_Int_30
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
             (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50)
      MAlonzo.Code.Once.IRTy.C_Float_32
        -> coe
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_Kb_144
             (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_float_52)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.⟪⟫-K
d_'10218''10219''45'K_1038 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IsBaseTypeI_110 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'10218''10219''45'K_1038 = erased
-- Once.LinCore.Bridge.IR.Translate.⟪⟫-TI
d_'10218''10219''45'TI_1064 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.IRTy.T_IRFunctor_4 ->
  MAlonzo.Code.Once.IRTy.T_WellFormedFI_132 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'10218''10219''45'TI_1064 = erased
-- Once.LinCore.Bridge.IR.Translate.⟪⌊⌋⟫-flat
d_'10218''8970''8971''10219''45'flat_1088 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'10218''8970''8971''10219''45'flat_1088 = erased
-- Once.LinCore.Bridge.IR.Translate.blk?
d_blk'63'_1106 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_BlkIR_772
d_blk'63'_1106 ~v0 ~v1 v2 v3 v4 = du_blk'63'_1106 v2 v3 v4
du_blk'63'_1106 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_BlkIR_772
du_blk'63'_1106 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_id_782
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'id_924)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C__'8728'__790 v4 v6 v7
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
             (coe du_blk'63'_1106 (coe v4) (coe v1) (coe v6))
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                     (coe du_blk'63'_1106 (coe v0) (coe v4) (coe v7))
                     (coe
                        (\ v9 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                             (coe
                                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45''8728'_936 v8
                                v9)))))
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_'10216'_'44'_'10217'_798 v6 v7
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v8 v9
               -> coe
                    MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                    (coe du_blk'63'_1106 (coe v0) (coe v8) (coe v6))
                    (coe
                       (\ v10 ->
                          coe
                            MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                            (coe du_blk'63'_1106 (coe v0) (coe v9) (coe v7))
                            (coe
                               (\ v11 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'pair_948
                                       v10 v11)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_fst_804
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'fst_954)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_snd_810
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'snd_960)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_inl_816
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'inl_966)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_inr_822
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'inr_972)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_case_830 v6 v7
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8853't__188 v8 v9
               -> coe
                    MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                    (coe du_blk'63'_1106 (coe v8) (coe v1) (coe v6))
                    (coe
                       (\ v10 ->
                          coe
                            MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                            (coe du_blk'63'_1106 (coe v9) (coe v1) (coe v7))
                            (coe
                               (\ v11 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'case_984
                                       v10 v11)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_terminal_834
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'term_988)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_initial_838
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'init_992)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_curry_850 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'curry_1006)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_apply_858
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v6 v7
               -> case coe v6 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_Fn_192 v8 v9 v10 v11
                      -> case coe v9 of
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                  (coe
                                     MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'apply_1012)
                           MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
                             -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_In_862
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'In_1016)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_out'45'μ_866
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'out_1020)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Cata_874 v6
        -> case coe v0 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 v7 v8
               -> case coe v8 of
                    MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 v9
                      -> coe
                           MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                           (coe
                              du_blk'63'_1106
                              (coe
                                 MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186 (coe v7)
                                 (coe
                                    MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v9)
                                    (coe v1)))
                              (coe v1) (coe v6))
                           (coe
                              (\ v10 ->
                                 coe
                                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'cata_1030
                                      v10)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Ana_884 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'ana_1042)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Out_888
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'Out_1046)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_in'45'ν_892
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'inν_1050)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Iter_902 v6 v7
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_const_906 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'const_1056)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_SigOp_910 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'op_1060)
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Call_920 v3 v4 v7
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_i'45'call_1070)
             MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.gd?
d_gd'63'_1180 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766 ->
  Maybe AgdaAny
d_gd'63'_1180 ~v0 ~v1 v2 v3 v4 v5 = du_gd'63'_1180 v2 v3 v4 v5
du_gd'63'_1180 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766 ->
  Maybe AgdaAny
du_gd'63'_1180 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160
        -> coe du_blk'63'_1106 (coe v0) (coe v1) (coe v3)
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.Hit
d_Hit_1192 a0 a1 a2 a3 = ()
data T_Hit_1192
  = C_hit_1212 Integer MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
               MAlonzo.Code.Once.LinCore.Core.Syntax.T__'8715''91'_'93'__740
-- Once.LinCore.Bridge.IR.Translate.Hit.l
d_l_1206 :: T_Hit_1192 -> Integer
d_l_1206 v0
  = case coe v0 of
      C_hit_1212 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.Hit.g
d_g_1208 ::
  T_Hit_1192 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158
d_g_1208 v0
  = case coe v0 of
      C_hit_1212 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.Hit.p
d_p_1210 ::
  T_Hit_1192 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T__'8715''91'_'93'__740
d_p_1210 v0
  = case coe v0 of
      C_hit_1212 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.Resolver
d_Resolver_1214 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 -> ()
d_Resolver_1214 = erased
-- Once.LinCore.Bridge.IR.Translate.unlinked-i
d_unlinked'45'i_1222 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_unlinked'45'i_1222 ~v0 = du_unlinked'45'i_1222
du_unlinked'45'i_1222 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
du_unlinked'45'i_1222
  = coe
      MAlonzo.Code.Once.SigOp.Info.C_mk'45'info''_124
      (coe
         MAlonzo.Code.Once.Spec.Name.C_canonical_12
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe ("Generators" :: Data.Text.Text))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe ("unlinked" :: Data.Text.Text))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
      (coe MAlonzo.Code.Once.SigOp.Info.C_haltsV_94)
      (coe MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94)
      (coe MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96)
-- Once.LinCore.Bridge.IR.Translate.unlinked
d_unlinked_1230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766
d_unlinked_1230 ~v0 ~v1 ~v2 ~v3 = du_unlinked_1230
du_unlinked_1230 ::
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766
du_unlinked_1230
  = coe
      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C__'8728'__790
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_Zero_184)
      (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_initial_838)
      (coe
         MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C__'8728'__790
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_'8988'_'8989'_534
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.du_sdom_698
               (coe
                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_sig_696
                  (coe MAlonzo.Code.Once.Spec.Type.C_Unit_18)
                  (coe MAlonzo.Code.Once.Spec.Type.C_Void_20)
                  (coe du_unlinked'45'i_1222))))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_SigOp_910
            (coe
               MAlonzo.Code.Once.LinCore.Core.Syntax.C_sig_696
               (coe MAlonzo.Code.Once.Spec.Type.C_Unit_18)
               (coe MAlonzo.Code.Once.Spec.Type.C_Void_20)
               (coe du_unlinked'45'i_1222)))
         (coe
            MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_terminal_834))
-- Once.LinCore.Bridge.IR.Translate.callAt
d_callAt_1238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  Maybe T_Hit_1192 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766
d_callAt_1238 ~v0 ~v1 ~v2 ~v3 v4 = du_callAt_1238 v4
du_callAt_1238 ::
  Maybe T_Hit_1192 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766
du_callAt_1238 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             C_hit_1212 v2 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Call_920 v2 v3 v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe du_unlinked_1230)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate._.trI
d_trI_1256 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1192) ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IR.T_IR_16 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766
d_trI_1256 v0 ~v1 v2 v3 v4 v5 = du_trI_1256 v0 v2 v3 v4 v5
du_trI_1256 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1192) ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IR.T_IR_16 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766
du_trI_1256 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.IR.C_id_20
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_id_782)
      MAlonzo.Code.Once.IR.C__'8728'__28 v6 v8 v9
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
             (coe du_trI_1256 (coe v0) (coe v1) (coe v6) (coe v3) (coe v8))
             (coe
                (\ v10 ->
                   coe
                     MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                     (coe du_trI_1256 (coe v0) (coe v1) (coe v2) (coe v6) (coe v9))
                     (coe
                        (\ v11 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                             (coe
                                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C__'8728'__790
                                (d_'10218'_'10219'_990 (coe v0) (coe v6)) v10 v11)))))
      MAlonzo.Code.Once.IR.C_'10216'_'44'_'10217'_36 v8 v9
        -> case coe v3 of
             MAlonzo.Code.Once.IRTy.C__'42'__20 v10 v11
               -> coe
                    MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                    (coe du_trI_1256 (coe v0) (coe v1) (coe v2) (coe v10) (coe v8))
                    (coe
                       (\ v12 ->
                          coe
                            MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                            (coe du_trI_1256 (coe v0) (coe v1) (coe v2) (coe v11) (coe v9))
                            (coe
                               (\ v13 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_'10216'_'44'_'10217'_798
                                       v12 v13)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_fst_42
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_fst_804)
      MAlonzo.Code.Once.IR.C_snd_48
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_snd_810)
      MAlonzo.Code.Once.IR.C_inl_54
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_inl_816)
      MAlonzo.Code.Once.IR.C_inr_60
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_inr_822)
      MAlonzo.Code.Once.IR.C_case_68 v8 v9
        -> case coe v2 of
             MAlonzo.Code.Once.IRTy.C__'43'__22 v10 v11
               -> coe
                    MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                    (coe du_trI_1256 (coe v0) (coe v1) (coe v10) (coe v3) (coe v8))
                    (coe
                       (\ v12 ->
                          coe
                            MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                            (coe du_trI_1256 (coe v0) (coe v1) (coe v11) (coe v3) (coe v9))
                            (coe
                               (\ v13 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_case_830 v12
                                       v13)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_terminal_72
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_terminal_834)
      MAlonzo.Code.Once.IR.C_initial_76
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_initial_838)
      MAlonzo.Code.Once.IR.C_curry_86 v9
        -> case coe v3 of
             MAlonzo.Code.Once.IRTy.C__'8667''91'_'93'__24 v10 v11 v12
               -> coe
                    MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                    (coe
                       du_trI_1256 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.IRTy.C__'42'__20 (coe v2) (coe v10))
                       (coe v12) (coe v9))
                    (coe
                       (\ v13 ->
                          coe
                            MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                            (coe
                               du_gd'63'_1180
                               (coe
                                  d_'10218'_'10219'_990 (coe v0)
                                  (coe MAlonzo.Code.Once.IRTy.C__'42'__20 (coe v2) (coe v10)))
                               (coe d_'10218'_'10219'_990 (coe v0) (coe v12))
                               (coe du_grade_988 (coe v11)) (coe v13))
                            (coe
                               (\ v14 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_curry_850
                                       v13 v14)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_apply_94
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_apply_858)
      MAlonzo.Code.Once.IR.C_In_98 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_In_862)
      MAlonzo.Code.Once.IR.C_out'45'μ_102 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_out'45'μ_866)
      MAlonzo.Code.Once.IR.C_Cata_110 v6 v9
        -> case coe v2 of
             MAlonzo.Code.Once.IRTy.C__'42'__20 v10 v11
               -> case coe v11 of
                    MAlonzo.Code.Once.IRTy.C_μ'45'type_26 v12
                      -> coe
                           MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                           (coe
                              du_trI_1256 (coe v0) (coe v1)
                              (coe
                                 MAlonzo.Code.Once.IRTy.C__'42'__20 (coe v10)
                                 (coe
                                    MAlonzo.Code.Once.IRTy.d_'10214'_'10215'TI_90 (coe v12)
                                    (coe v3)))
                              (coe v3) (coe v9))
                           (coe
                              (\ v13 ->
                                 coe
                                   MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                   (coe
                                      MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Cata_874
                                      v13)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_Out_114 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Out_888)
      MAlonzo.Code.Once.IR.C_in'45'ν_118 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_in'45'ν_892)
      MAlonzo.Code.Once.IR.C_Ana_126 v6 v9
        -> case coe v2 of
             MAlonzo.Code.Once.IRTy.C__'42'__20 v10 v11
               -> case coe v3 of
                    MAlonzo.Code.Once.IRTy.C_ν'45'type_28 v12
                      -> coe
                           MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                           (coe
                              du_trI_1256 (coe v0) (coe v1) (coe v2)
                              (coe
                                 MAlonzo.Code.Once.IRTy.d_'10214'_'10215'TI_90 (coe v12) (coe v11))
                              (coe v9))
                           (coe
                              (\ v13 ->
                                 coe
                                   MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                                   (coe
                                      du_blk'63'_1106
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
                                         (coe d_'10218'_'10219'_990 (coe v0) (coe v10))
                                         (coe d_'10218'_'10219'_990 (coe v0) (coe v11)))
                                      (coe
                                         MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
                                         (coe d_lf_992 (coe v0) (coe v12))
                                         (coe d_'10218'_'10219'_990 (coe v0) (coe v11)))
                                      (coe v13))
                                   (coe
                                      (\ v14 ->
                                         coe
                                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                           (coe
                                              MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Ana_884
                                              v13 v14)))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_Iter_134 v8
        -> case coe v2 of
             MAlonzo.Code.Once.IRTy.C__'42'__20 v9 v10
               -> coe
                    MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                    (coe
                       du_trI_1256 (coe v0) (coe v1) (coe v2)
                       (coe MAlonzo.Code.Once.IRTy.C__'43'__22 (coe v3) (coe v10))
                       (coe v8))
                    (coe
                       (\ v11 ->
                          coe
                            MAlonzo.Code.Data.Maybe.Base.du__'62''62''61'__72
                            (coe
                               du_blk'63'_1106 (coe d_'10218'_'10219'_990 (coe v0) (coe v2))
                               (coe
                                  d_'10218'_'10219'_990 (coe v0)
                                  (coe MAlonzo.Code.Once.IRTy.C__'43'__22 (coe v3) (coe v10)))
                               (coe v11))
                            (coe
                               (\ v12 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                    (coe
                                       MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_Iter_902 v11
                                       v12)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_const_138 v6 v7
        -> coe
             seq (coe v6)
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_const_906 v7))
      MAlonzo.Code.Once.IR.C_SigOp_144 v5 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C_SigOp_910
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_sig_696 (coe v5) (coe v6)
                   (coe v7)))
      MAlonzo.Code.Once.IR.C_Call_150 v7
        -> coe du_callAt_1238 (coe v1 v7 v2 v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.TrProg
d_TrProg_1370 a0 = ()
data T_TrProg_1370
  = C_trProg_1384 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730
                  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_Prog_1340
                  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
                   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
                   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1192)
-- Once.LinCore.Bridge.IR.Translate.TrProg.Γ
d_Γ_1378 ::
  T_TrProg_1370 -> MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730
d_Γ_1378 v0
  = case coe v0 of
      C_trProg_1384 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.TrProg.prog
d_prog_1380 ::
  T_TrProg_1370 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_Prog_1340
d_prog_1380 v0
  = case coe v0 of
      C_trProg_1384 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.TrProg.rs
d_rs_1382 ::
  T_TrProg_1370 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1192
d_rs_1382 v0
  = case coe v0 of
      C_trProg_1384 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.weaken
d_weaken_1394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sg_706 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  T_Hit_1192 -> T_Hit_1192
d_weaken_1394 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_weaken_1394 v5
du_weaken_1394 :: T_Hit_1192 -> T_Hit_1192
du_weaken_1394 v0
  = case coe v0 of
      C_hit_1212 v1 v2 v3
        -> coe
             C_hit_1212 (coe v1) (coe v2)
             (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_there_756 v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.extend-at
d_extend'45'at_1414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1192) ->
  MAlonzo.Code.Once.Denotation.Program.T_IRFun_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_Hit_1192
d_extend'45'at_1414 ~v0 v1 v2 v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_extend'45'at_1414 v1 v2 v3 v5 v6 v7 v8 v9 v10
du_extend'45'at_1414 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1192) ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_Hit_1192
du_extend'45'at_1414 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = case coe v6 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v9 v10
        -> if coe v9
             then coe
                    seq (coe v10)
                    (case coe v7 of
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v11 v12
                         -> if coe v11
                              then coe
                                     seq (coe v12)
                                     (case coe v8 of
                                        MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v13 v14
                                          -> if coe v13
                                               then coe
                                                      seq (coe v14)
                                                      (coe
                                                         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                                         (coe
                                                            C_hit_1212
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.du_len_736
                                                               (coe v0))
                                                            (coe v1)
                                                            (coe
                                                               MAlonzo.Code.Once.LinCore.Core.Syntax.C_here_746)))
                                               else coe
                                                      seq (coe v14)
                                                      (coe
                                                         MAlonzo.Code.Data.Maybe.Base.du_map_64
                                                         (coe du_weaken_1394) (coe v2 v3 v4 v5))
                                        _ -> MAlonzo.RTE.mazUnreachableError)
                              else coe
                                     seq (coe v12)
                                     (coe
                                        MAlonzo.Code.Data.Maybe.Base.du_map_64 (coe du_weaken_1394)
                                        (coe v2 v3 v4 v5))
                       _ -> MAlonzo.RTE.mazUnreachableError)
             else coe
                    seq (coe v10)
                    (coe
                       MAlonzo.Code.Data.Maybe.Base.du_map_64 (coe du_weaken_1394)
                       (coe v2 v3 v4 v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.extend
d_extend_1480 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1192) ->
  MAlonzo.Code.Once.Denotation.Program.T_IRFun_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1192
d_extend_1480 ~v0 v1 v2 v3 v4 v5 v6 v7
  = du_extend_1480 v1 v2 v3 v4 v5 v6 v7
du_extend_1480 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Gr_158 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1192) ->
  MAlonzo.Code.Once.Denotation.Program.T_IRFun_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1192
du_extend_1480 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_extend'45'at_1414 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)
      (coe v6)
      (coe
         MAlonzo.Code.Once.CanonicalName.d__'8799''7580'__4
         (coe MAlonzo.Code.Once.Denotation.Program.d_fname_16 (coe v3))
         (coe v4))
      (coe
         MAlonzo.Code.Once.IRTy.d__'8799'IRTy__232
         (coe MAlonzo.Code.Once.Denotation.Program.d_fdom_18 (coe v3))
         (coe v5))
      (coe
         MAlonzo.Code.Once.IRTy.d__'8799'IRTy__232
         (coe MAlonzo.Code.Once.Denotation.Program.d_fcod_20 (coe v3))
         (coe v6))
-- Once.LinCore.Bridge.IR.Translate.entry-at
d_entry'45'at_1500 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_Prog_1340 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1192) ->
  MAlonzo.Code.Once.Denotation.Program.T_IRFun_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766 ->
  Maybe MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_BlkIR_772 ->
  T_TrProg_1370
d_entry'45'at_1500 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> coe
             C_trProg_1384
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_once_154)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                   (coe
                      d_'10218'_'10219'_990 (coe v0)
                      (coe MAlonzo.Code.Once.Denotation.Program.d_fdom_18 (coe v4)))
                   (coe
                      d_'10218'_'10219'_990 (coe v0)
                      (coe MAlonzo.Code.Once.Denotation.Program.d_fcod_20 (coe v4)))))
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C__'9657'_'8739'__1354
                v2 v5 v7)
             (coe
                du_extend_1480 (coe v1)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_act_160) (coe v3)
                (coe v4))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             C_trProg_1384
             (coe
                MAlonzo.Code.Once.LinCore.Core.Syntax.C__'9656'__734 (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.Core.Syntax.C_sg_728
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_once_154)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162)
                   (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
                   (coe
                      d_'10218'_'10219'_990 (coe v0)
                      (coe MAlonzo.Code.Once.Denotation.Program.d_fdom_18 (coe v4)))
                   (coe
                      d_'10218'_'10219'_990 (coe v0)
                      (coe MAlonzo.Code.Once.Denotation.Program.d_fcod_20 (coe v4)))))
             (coe
                MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.C__'9657'_'8739'__1354
                v2 v5 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
             (coe
                du_extend_1480 (coe v1)
                (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_eff_162) (coe v3)
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate.entry
d_entry_1524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_Prog_1340 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1192) ->
  MAlonzo.Code.Once.Denotation.Program.T_IRFun_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766 ->
  T_TrProg_1370
d_entry_1524 v0 v1 v2 v3 v4 v5
  = coe
      d_entry'45'at_1500 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5)
      (coe
         du_blk'63'_1106
         (coe
            d_'10218'_'10219'_990 (coe v0)
            (coe MAlonzo.Code.Once.Denotation.Program.d_fdom_18 (coe v4)))
         (coe
            d_'10218'_'10219'_990 (coe v0)
            (coe MAlonzo.Code.Once.Denotation.Program.d_fcod_20 (coe v4)))
         (coe v5))
-- Once.LinCore.Bridge.IR.Translate._.Tr
d_Tr_1546 a0 a1 a2 a3 a4 a5 a6 = ()
data T_Tr_1546
  = C_t'45'id_1550 | C_t'45''8728'_1566 T_Tr_1546 T_Tr_1546 |
    C_t'45'pair_1582 T_Tr_1546 T_Tr_1546 | C_t'45'fst_1588 |
    C_t'45'snd_1594 | C_t'45'inl_1600 | C_t'45'inr_1606 |
    C_t'45'case_1622 T_Tr_1546 T_Tr_1546 | C_t'45'term_1626 |
    C_t'45'init_1630 | C_t'45'curry_1646 T_Tr_1546 |
    C_t'45'apply_1654 | C_t'45'In_1662 | C_t'45'out_1670 |
    C_t'45'cata_1686 MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766
                     T_Tr_1546 |
    C_t'45'Out_1694 | C_t'45'inν_1702 |
    C_t'45'ana_1720 MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766
                    T_Tr_1546 |
    C_t'45'iter_1734 T_Tr_1546 | C_t'45'int_1738 | C_t'45'float_1742 |
    C_t'45'op_1750 | C_t'45'hit_1764 | C_t'45'miss_1772
-- Once.LinCore.Bridge.IR.Translate._.bind-just
d_bind'45'just_1786 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1192) ->
  () ->
  () ->
  Maybe AgdaAny ->
  (AgdaAny -> Maybe AgdaAny) ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bind'45'just_1786 ~v0 ~v1 ~v2 ~v3 ~v4 v5 ~v6 ~v7 v8
  = du_bind'45'just_1786 v5 v8
du_bind'45'just_1786 ::
  Maybe AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bind'45'just_1786 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate._.trI-Tr
d_trI'45'Tr_1800 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1192) ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IR.T_IR_16 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Tr_1546
d_trI'45'Tr_1800 v0 ~v1 v2 v3 v4 v5 ~v6 ~v7
  = du_trI'45'Tr_1800 v0 v2 v3 v4 v5
du_trI'45'Tr_1800 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1192) ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IR.T_IR_16 -> T_Tr_1546
du_trI'45'Tr_1800 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Once.IR.C_id_20 -> coe C_t'45'id_1550
      MAlonzo.Code.Once.IR.C__'8728'__28 v6 v8 v9
        -> coe
             C_t'45''8728'_1566
             (coe
                du_trI'45'Tr_1800 (coe v0) (coe v1) (coe v6) (coe v3) (coe v8))
             (coe
                du_trI'45'Tr_1800 (coe v0) (coe v1) (coe v2) (coe v6) (coe v9))
      MAlonzo.Code.Once.IR.C_'10216'_'44'_'10217'_36 v8 v9
        -> case coe v3 of
             MAlonzo.Code.Once.IRTy.C__'42'__20 v10 v11
               -> coe
                    C_t'45'pair_1582
                    (coe
                       du_trI'45'Tr_1800 (coe v0) (coe v1) (coe v2) (coe v10) (coe v8))
                    (coe
                       du_trI'45'Tr_1800 (coe v0) (coe v1) (coe v2) (coe v11) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_fst_42 -> coe C_t'45'fst_1588
      MAlonzo.Code.Once.IR.C_snd_48 -> coe C_t'45'snd_1594
      MAlonzo.Code.Once.IR.C_inl_54 -> coe C_t'45'inl_1600
      MAlonzo.Code.Once.IR.C_inr_60 -> coe C_t'45'inr_1606
      MAlonzo.Code.Once.IR.C_case_68 v8 v9
        -> case coe v2 of
             MAlonzo.Code.Once.IRTy.C__'43'__22 v10 v11
               -> coe
                    C_t'45'case_1622
                    (coe
                       du_trI'45'Tr_1800 (coe v0) (coe v1) (coe v10) (coe v3) (coe v8))
                    (coe
                       du_trI'45'Tr_1800 (coe v0) (coe v1) (coe v11) (coe v3) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_terminal_72 -> coe C_t'45'term_1626
      MAlonzo.Code.Once.IR.C_initial_76 -> coe C_t'45'init_1630
      MAlonzo.Code.Once.IR.C_curry_86 v9
        -> case coe v3 of
             MAlonzo.Code.Once.IRTy.C__'8667''91'_'93'__24 v10 v11 v12
               -> coe
                    C_t'45'curry_1646
                    (coe
                       du_trI'45'Tr_1800 (coe v0) (coe v1)
                       (coe MAlonzo.Code.Once.IRTy.C__'42'__20 (coe v2) (coe v10))
                       (coe v12) (coe v9))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_apply_94 -> coe C_t'45'apply_1654
      MAlonzo.Code.Once.IR.C_In_98 v6 -> coe C_t'45'In_1662
      MAlonzo.Code.Once.IR.C_out'45'μ_102 v6 -> coe C_t'45'out_1670
      MAlonzo.Code.Once.IR.C_Cata_110 v6 v9
        -> case coe v2 of
             MAlonzo.Code.Once.IRTy.C__'42'__20 v10 v11
               -> case coe v11 of
                    MAlonzo.Code.Once.IRTy.C_μ'45'type_26 v12
                      -> coe
                           C_t'45'cata_1686
                           (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                              (coe
                                 du_bind'45'just_1786
                                 (coe
                                    du_trI_1256 (coe v0) (coe v1)
                                    (coe
                                       MAlonzo.Code.Once.IRTy.C__'42'__20 (coe v10)
                                       (coe
                                          MAlonzo.Code.Once.IRTy.d_'10214'_'10215'TI_90 (coe v12)
                                          (coe v3)))
                                    (coe v3) (coe v9))
                                 erased))
                           (coe
                              du_trI'45'Tr_1800 (coe v0) (coe v1)
                              (coe
                                 MAlonzo.Code.Once.IRTy.C__'42'__20 (coe v10)
                                 (coe
                                    MAlonzo.Code.Once.IRTy.d_'10214'_'10215'TI_90 (coe v12)
                                    (coe v3)))
                              (coe v3) (coe v9))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_Out_114 v6 -> coe C_t'45'Out_1694
      MAlonzo.Code.Once.IR.C_in'45'ν_118 v6 -> coe C_t'45'inν_1702
      MAlonzo.Code.Once.IR.C_Ana_126 v6 v9
        -> case coe v2 of
             MAlonzo.Code.Once.IRTy.C__'42'__20 v10 v11
               -> case coe v3 of
                    MAlonzo.Code.Once.IRTy.C_ν'45'type_28 v12
                      -> coe
                           C_t'45'ana_1720
                           (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                              (coe
                                 du_bind'45'just_1786
                                 (coe
                                    du_trI_1256 (coe v0) (coe v1) (coe v2)
                                    (coe
                                       MAlonzo.Code.Once.IRTy.d_'10214'_'10215'TI_90 (coe v12)
                                       (coe v11))
                                    (coe v9))
                                 erased))
                           (coe
                              du_trI'45'Tr_1800 (coe v0) (coe v1) (coe v2)
                              (coe
                                 MAlonzo.Code.Once.IRTy.d_'10214'_'10215'TI_90 (coe v12) (coe v11))
                              (coe v9))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_Iter_134 v8
        -> case coe v2 of
             MAlonzo.Code.Once.IRTy.C__'42'__20 v9 v10
               -> coe
                    C_t'45'iter_1734
                    (coe
                       du_trI'45'Tr_1800 (coe v0) (coe v1) (coe v2)
                       (coe MAlonzo.Code.Once.IRTy.C__'43'__22 (coe v3) (coe v10))
                       (coe v8))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_const_138 v6 v7
        -> case coe v6 of
             MAlonzo.Code.Once.IRTy.C_fits'45'int_516 -> coe C_t'45'int_1738
             MAlonzo.Code.Once.IRTy.C_fits'45'float_518 -> coe C_t'45'float_1742
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.IR.C_SigOp_144 v5 v6 v7 -> coe C_t'45'op_1750
      MAlonzo.Code.Once.IR.C_Call_150 v7
        -> coe du_call'45'tr_1956 (coe v1 v7 v2 v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.Bridge.IR.Translate._._.call-tr
d_call'45'tr_1956 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
   MAlonzo.Code.Once.IRTy.T_IRTy_6 -> Maybe T_Hit_1192) ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.IRTy.T_IRTy_6 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe T_Hit_1192 ->
  MAlonzo.Code.Once.LinCore.Bridge.IR.PassSyntax.T_IR_766 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Tr_1546
d_call'45'tr_1956 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11
  = du_call'45'tr_1956 v8
du_call'45'tr_1956 :: Maybe T_Hit_1192 -> T_Tr_1546
du_call'45'tr_1956 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe seq (coe v1) (coe C_t'45'hit_1764)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe C_t'45'miss_1772
      _ -> MAlonzo.RTE.mazUnreachableError
